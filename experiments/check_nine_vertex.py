"""Verify both order-nine examples directly from their adjacency lists."""
from itertools import combinations

from verify_witness import bfs, inspect


def main():
    marks = [0, 3, 4, 5, 6, 7, 8]
    edges = {(a, b) for a, b in combinations(range(9), 2) if a//3 != b//3}
    cases = (("complete", edges), ("two-deletions", edges - {(1, 3), (2, 6)}))
    for name, graph_edges in cases:
        record = {"n": 9, "edges": sorted(graph_edges), "visible": marks}
        info = inspect(record)
        if info["diameter"] != 2 or not info["gp3_certificate"] or info["gp4_count"] or info["hidden"]:
            raise ValueError((name, info))
        adj = [set() for _ in range(9)]
        for a, b in graph_edges:
            adj[a].add(b)
            adj[b].add(a)
        for eight in combinations(range(9), 8):
            selected = set(eight)
            if all(bfs(adj, a, selected-{a, b})[b] == bfs(adj, a)[b]
                   for a, b in combinations(eight, 2)):
                raise ValueError((name, eight))
        missing = [(a, b) for a, b in combinations(marks, 2) if b not in adj[a]]
        single = [v for v in sorted(set(range(9))-set(marks))
                  if all({a, b} <= adj[v] for a, b in missing)]
        if single != ([1, 2] if name == "complete" else []):
            raise ValueError((name, single))
        print(f"PASS {name} n=9 D=2 gp=3 mu=7 gp4_checked=126 eight_sets_checked=9 "
              f"single_intermediaries={single}")


if __name__ == "__main__":
    main()
