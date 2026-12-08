"""Independent check of a proposed witness using breadth-first search."""
from collections import deque
from itertools import combinations
from math import inf
import argparse
import json


def bfs(adj, source, forbidden=frozenset()):
    distance = [inf] * len(adj)
    distance[source] = 0
    todo = deque([source])
    while todo:
        v = todo.popleft()
        for w in adj[v]:
            if w not in forbidden and distance[w] == inf:
                distance[w] = distance[v] + 1
                todo.append(w)
    return distance


def inspect(record):
    n = record["n"]
    vertices = range(n)
    adj = [set() for _ in vertices]
    for a, b in record["edges"]:
        if not (a in vertices and b in vertices and a != b and b not in adj[a]):
            raise ValueError(f"Invalid or repeated edge: {a}, {b}")
        adj[a].add(b)
        adj[b].add(a)
    marked = set(record["visible"])
    if len(marked) != len(record["visible"]) or not marked.issubset(vertices):
        raise ValueError("Invalid marked vertices")
    distance = [bfs(adj, v) for v in vertices]
    if inf in distance[0]:
        raise ValueError("Graph is disconnected")

    def general_position(points):
        for a, b, c in combinations(points, 3):
            sides = sorted((distance[a][b], distance[b][c], distance[c][a]))
            if sides[0] + sides[1] == sides[2]:
                return False
        return True

    triples = next((t for t in combinations(vertices, 3) if general_position(t)), None)
    quads = [q for q in combinations(vertices, 4) if general_position(q)]
    hidden = [(a, b) for a, b in combinations(sorted(marked), 2)
              if bfs(adj, a, marked - {a, b})[b] != distance[a][b]]
    return {
        "order": n, "diameter": max(map(max, distance)), "size": len(marked),
        "gp3_certificate": triples, "gp4_count": len(quads),
        "first_gp4": quads[0] if quads else None, "hidden": hidden,
        "target_met": triples is not None and not quads and not hidden and len(marked) >= 8,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("records", nargs="+")
    args = parser.parse_args()
    for path in args.records:
        with open(path, encoding="utf-8-sig") as stream:
            rows = [json.loads(line) for line in stream if line.strip()]
        candidates = [row for row in rows if "edges" in row]
        if not candidates:
            raise ValueError(f"No candidate in {path}")
        print(json.dumps(dict(path=path, **inspect(candidates[-1]))))
