"""Compare pinned walk and metric encodings with graph-level predicates."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import sys

from verify_witness import bfs, inspect


def graph(edges, marks, n=None):
    return {"n": n if n is not None else 1 + max(max(e) for e in edges),
            "edges": edges, "visible": marks}


def cycle(n, marks):
    return graph([(i, (i+1) % n) for i in range(n)], marks, n)


def adjacency(record):
    adj = [set() for _ in range(record["n"])]
    for a, b in record["edges"]:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def shortest_avoiding(adj, marks, a, b):
    allowed = set(range(len(adj))) - set(marks) | {a, b}
    distance = bfs(adj, a, set(range(len(adj))) - allowed)
    if distance[b] != bfs(adj, a)[b]:
        raise ValueError("No avoiding shortest path for marked endpoints")
    path = [b]
    while path[-1] != a:
        v = path[-1]
        path.append(min(u for u in adj[v] & allowed if distance[u] == distance[v] - 1))
    return path[::-1]


def pinning_order(adj, marks, fixed, lex):
    distance = [bfs(adj, v) for v in range(len(adj))]
    free = set(range(len(adj))) - set(marks)
    if not fixed:
        a = marks[0]
        return ([a] + sorted(marks[1:], key=lambda v: distance[a][v]) +
                sorted(free, key=lambda v: distance[a][v]))
    a, b = max(combinations(marks, 2), key=lambda t: distance[t[0]][t[1]])
    other = set(marks) - {a, b}
    if lex and min(distance[a][v] for v in other) > min(distance[b][v] for v in other):
        a, b = b, a
    internal = shortest_avoiding(adj, marks, a, b)[1:-1]
    def key(v):
        return (distance[a][v], distance[b][v] if lex else 0)
    return [a, b, *sorted(other, key=key), *internal, *sorted(free-set(internal), key=key)]


def pruning_conditions(adj, size, m):
    vertices = set(range(len(adj)))
    marks = set(range(size))
    unmarked = vertices - marks
    dist = [bfs(adj, v) for v in vertices]
    minimal = all(any(w not in adj[v] and not ((adj[v] & adj[w] & unmarked) - {u})
                      for v, w in combinations(adj[u], 2)) for u in unmarked)
    leaves = [v for v in marks if len(adj[v]) == 1]
    supports = [next(iter(adj[v])) for v in leaves]
    leaf_structure = (len(leaves) <= 3 and len(set(supports)) == len(leaves)
                      and all(v not in marks and len(adj[v]) >= 3 for v in supports))
    intervals = all(sum(dist[a][x]+dist[x][b] == dist[a][b] for a,b in combinations(leaves, 2)) != 2
                    for x in marks - set(leaves)) if len(leaves) == 3 else True
    route_minimal = True
    if m is not None:
        route = [0, *range(size,size + m - 1), 1]
        outside = vertices - set(route)
        components = []
        remaining = set(outside)
        while remaining:
            root = min(remaining)
            dist_off = bfs(adj,root,vertices-outside)
            component = {u for u in remaining if dist_off[u] < float("inf")}
            components.append(component)
            remaining -= component
        attachments = [set.union(*(adj[v] for v in c)) - outside for c in components]
        route_minimal = (all(c & marks for c in components) and
                         all(any(a.intersection(route[:i+1]) and a.intersection(route[i+1:])
                                 for a in attachments) for i in range(1,m-1)))
    return minimal, route_minimal, leaf_structure, intervals, len(leaves)


def run_case(record, bound, metric, flags, solver_cls, encode):
    adj = adjacency(record)
    marks = record["visible"]
    n, k = len(adj),len(marks)
    info = inspect(record)
    m = flags.get("marked_diameter")
    labels = pinning_order(adj,marks,m is not None,flags.get("lex_distances",False))
    inverse = {v:i for i,v in enumerate(labels)}
    ordered = [{inverse[u] for u in adj[v]} for v in labels]
    minimal, route, leaves, intervals, leaf_count = pruning_conditions(ordered,k,m)
    cap = flags.get("degree_cap",n)
    expected = (info["diameter"] <= bound and not info["gp4_count"] and not info["hidden"]
                and max(map(len,adj)) <= cap and (not flags.get("minimal_order") or minimal)
                and (not flags.get("route_minimal") or route)
                and (not flags.get("leaf_structure") or leaves and
                     (not flags.get("leaf_intervals",True) or intervals)))
    with solver_cls(name="cadical195") as solver:
        edges = encode(solver,n,bound,k,metric_encoding=metric,**flags)
        pins = [literal if b in ordered[a] else -literal for (a,b),literal in edges.items()]
        actual = solver.solve(assumptions=pins)
        if actual != expected:
            raise ValueError((record, bound, metric, flags, expected, actual))
    return actual, leaf_count


def fixtures(rng):
    for n in range(6,12):
        base = cycle(n,[0,n//3,2*n//3])
        yield base
        for _ in range(12):
            # A random spanning tree guarantees connectivity. Sparse extra
            # edges and independently sampled labels test both kinds of rejection.
            edges = {tuple(sorted((v,rng.randrange(v)))) for v in range(1,n)}
            edges.update(e for e in combinations(range(n),2) if rng.random()<0.08)
            labels = rng.sample(range(n),n)
            yield graph([(labels[a],labels[b]) for a,b in sorted(edges)],rng.sample(labels,3),n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pysat-dir", type=Path)
    args = parser.parse_args()
    if args.pysat_dir:
        sys.path.insert(0,str(args.pysat_dir.resolve()))
    from pysat.solvers import Solver
    from search import encode

    count = Counter()
    for record in fixtures(random.Random(20261208)):
        d = inspect(record)["diameter"]
        if d < 3:
            continue
        for metric in (False,True):
            for bound in (d-1,d):
                verdict,_ = run_case(record,bound,metric,{},Solver,encode)
                count[("metric" if metric else "walk",bound,verdict)] += 1
    print("Differential seed 20261208, rows are encoder, D0, SAT, UNSAT")
    for enc,d in sorted({(enc,d) for enc,d,_ in count}):
        print(f"{enc} {d} {count[enc,d,True]} {count[enc,d,False]}")

    tripod_edges = [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)]
    tripod = graph(tripod_edges,[2,4,6])
    partial_tripod = graph(tripod_edges,[1,4,6])
    leaf_triangle = graph([(0,1),(1,2),(0,2),(0,3),(1,4),(2,5)],[3,4,5])
    active_intervals = graph([(0,4),(0,5),(0,6),(1,4),(2,5),(3,6),(4,5),(4,6)],[0,1,2,3])
    ring = cycle(8,[0,3,5])
    sharp = json.loads(Path(__file__).with_name("sharp-seven.json").read_text(encoding="utf-8"))
    tests = [
        ("distinguished path",ring,{"marked_diameter":3},True),
        ("X lexicographic relabeling",ring,{"marked_diameter":3,"lex_distances":True},True),
        ("single-vertex minimality",ring,{"minimal_order":True},True),
        ("single-vertex redundant tail",partial_tripod,{"minimal_order":True},False),
        ("R bypasses present",ring,{"marked_diameter":3,"minimal_order":True,"route_minimal":True},True),
        ("R bridge",tripod,{"marked_diameter":4,"minimal_order":True,"route_minimal":True},False),
        ("G degree cap and local GP",ring,{"degree_cap":5,"local_gp":True},True),
        ("G degree cap violated",sharp,{"degree_cap":5,"local_gp":True},False),
        ("L leaf supports",leaf_triangle,{"leaf_structure":True,"leaf_intervals":False},True),
        ("L support of degree two",tripod,{"leaf_structure":True,"leaf_intervals":False},False),
        ("I active three-leaf interval guards",active_intervals,{"leaf_structure":True},True),
    ]
    for name,record,flags,expected in tests:
        d = max(3,inspect(record)["diameter"])
        for metric in (False,True):
            verdict,n_leaves = run_case(record,d,metric,flags,Solver,encode)
            if verdict != expected:
                raise ValueError((name,verdict,expected))
            print(f"PASS {name}; {'metric' if metric else 'walk'}; D0={d}; "
                  f"marked_leaves={n_leaves}; {'SAT' if verdict else 'UNSAT'}")
    print(f"PASS {sum(count.values())} differential pins and {len(tests)*2} clause-family controls")


if __name__ == "__main__":
    main()
