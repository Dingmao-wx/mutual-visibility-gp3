"""Check the original encoders on a pinned seven-mark graph."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

from verify_witness import bfs, inspect


def relabel(graph, exact):
    n = graph["n"]
    adj = [set() for _ in range(n)]
    for a, b in graph["edges"]:
        adj[a].add(b)
        adj[b].add(a)
    marks = graph["visible"]
    distances = [bfs(adj, v) for v in range(n)]
    if exact:
        start, end = max(combinations(marks, 2), key=lambda pair: distances[pair[0]][pair[1]])
        ordered = [end, *sorted((v for v in marks if v not in (start, end)),
                               key=lambda v: (distances[start][v], v))]
    else:
        start = marks[0]
        ordered = sorted(marks[1:], key=lambda v: (distances[start][v], v))
    labels = [start, *ordered, *(v for v in range(n) if v not in marks)]
    return [{i for i, v in enumerate(labels) if v in adj[u]} for u in labels]


def check_model(clauses, assumptions, solver_class, expected):
    with solver_class(name="cadical195", bootstrap_with=clauses) as solver:
        assert solver.solve(assumptions=assumptions) == expected
        if expected:
            model = set(solver.get_model())
            assert set(assumptions) <= model
            assert all(any(literal in model for literal in clause) for clause in clauses)


def fixed_order(graph, metric, expected, solver_class, cnf_class, encode):
    adj = relabel(graph, exact=False)
    formula = cnf_class()

    class Sink:
        add_clause = staticmethod(formula.append)

    edges = encode(Sink(), len(adj), 2, len(graph["visible"]), metric_encoding=metric)
    pins = [var if b in adj[a] else -var for (a, b), var in edges.items()]
    check_model(formula.clauses, pins, solver_class, expected)
    return len(formula.clauses)


def local_metric(graph, exact, expected, solver_class, routes_class):
    adj = relabel(graph, exact=exact)
    size = len(graph["visible"])
    limit = 2 if exact else 3
    routes = routes_class(size, limit, exact=exact)
    labels = {v: v for v in range(size)}
    offset = size
    distances = [bfs(adj, v) for v in range(len(adj))]
    for a, b in routes.pairs:
        base = offset
        offset = routes.witnesses((a, b), offset)
        if distances[a][b] == 2:
            [midpoint] = (adj[a] & adj[b]) - set(range(size))
            labels[base] = midpoint
    pins = [choices[distances[labels[a]][labels[b]]]
            for (a, b), choices in routes.value.items() if a in labels and b in labels]
    check_model(routes.clauses.clauses, pins, solver_class, expected)
    return len(routes.clauses.clauses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pysat-dir", type=Path, help="optional path to python-sat")
    args = parser.parse_args()
    if args.pysat_dir:
        sys.path.insert(0, str(args.pysat_dir.resolve()))

    from local_routes_cnf import LocalRoutes
    from pysat.formula import CNF
    from pysat.solvers import Solver
    from search import encode

    path = Path(__file__).with_name("sharp-seven.json")
    example = json.loads(path.read_text(encoding="utf-8"))
    complete = dict(example, edges=[*example["edges"], [2, 5]])
    for graph in (example, complete):
        status = inspect(graph)
        assert status["size"] == 7 and status["diameter"] == 2
        assert status["gp3_certificate"] and status["gp4_count"] == 0 and not status["hidden"]
    # The negative control keeps diameter two and visibility but violates gp <= 3.
    negative = {"n": 8, "edges": list(combinations(range(8), 2)), "visible": list(range(7))}
    negative["edges"].remove((0, 1))
    bad_status = inspect(negative)
    assert bad_status["diameter"] == 2 and bad_status["gp4_count"] > 0 and not bad_status["hidden"]

    cases = (("K233-minus-edge", example, True), ("K233", complete, True),
             ("near-complete", negative, False))
    for name, graph, expected in cases:
        configurations = (
            ("fixed walk D<=2", fixed_order(graph, False, expected, Solver, CNF, encode)),
            ("fixed metric D<=2", fixed_order(graph, True, expected, Solver, CNF, encode)),
            ("local m<=3", local_metric(graph, False, expected, Solver, LocalRoutes)),
            ("local m=2", local_metric(graph, True, expected, Solver, LocalRoutes)),
        )
        for regime, count in configurations:
            print(f"{name}: {regime}, {'SAT' if expected else 'UNSAT'}, {count} clauses before pins")


if __name__ == "__main__":
    main()
