"""Necessary bounded-distance conditions on a marked mutually visible set."""
import argparse
from itertools import combinations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tmp" / "pylibs"))
from pysat.formula import CNF, IDPool


class LocalRoutes:
    def __init__(self, size, limit, exact=False):
        self.size = size
        self.limit = limit
        self.ids = IDPool()
        self.clauses = CNF()
        self.value = {}
        self.eqsum = {}
        self.pairs = list(combinations(range(size), 2))
        for x, y in self.pairs:
            self.distance(x, y, limit)
        self.metric(range(size))
        # If exact, label a pair attaining the marked diameter 0 and 1.
        if exact:
            self.add(self.value[0, 1][limit])
        # Sort labels not fixed above by distance from 0.
        for i in range(2 if exact else 1, size - 1):
            for a in range(1, limit + 1):
                for b in range(1, a):
                    self.add(-self.value[0, i][a], -self.value[0, i + 1][b])

    def add(self, *terms):
        terms = list(dict.fromkeys(terms))
        if not any(-lit in terms for lit in terms):
            self.clauses.append(terms)

    def distance(self, x, y, limit, lower=1):
        key = tuple(sorted((x, y)))
        values = {k: self.ids.id() for k in range(lower, limit + 1)}
        self.value[key] = values
        self.add(*values.values())
        for a, b in combinations(values.values(), 2):
            self.add(-a, -b)
        return values

    def triangle(self, triple, guard=()):
        distances = [self.value[pair] for pair in combinations(triple, 2)]
        equal = self.ids.id()
        for data in product(*(d.items() for d in distances)):
            lengths = sorted(k for k, _ in data)
            antecedents = [-lit for _, lit in data]
            if sum(lengths[:2]) < lengths[2]:
                self.add(*guard, *antecedents)
            else:
                self.add(*guard, *antecedents,
                         equal if sum(lengths[:2]) == lengths[2] else -equal)
        self.eqsum[triple] = equal

    def quad(self, quad, guard=()):
        self.add(*guard, *(self.eqsum[triple] for triple in combinations(quad, 3)))

    def metric(self, vertices, new=None):
        for triple in combinations(vertices, 3):
            if new is None or any(v in new for v in triple):
                self.triangle(triple)
        for quad in combinations(vertices, 4):
            if new is None or any(v in new for v in quad):
                self.quad(quad)

    def witnesses(self, pair, offset, lengths=None, anchors=()):
        a, b = pair
        marked = list(range(self.size))
        # Each distance has its own possible route. These points represent
        # actual distinct vertices only when the marked distance equals length.
        for length in range(2, self.limit + 1) if lengths is None else lengths:
            selected = list(range(offset, offset + length - 1))
            offset += length - 1
            trigger = self.value[pair][length]
            ordered = [a, *selected, b]
            for index, x in enumerate(selected, 1):
                max_to_marked = self.limit + min(index, length - index)
                for y in marked:
                    self.distance(y, x, max_to_marked)
                for earlier in selected[:index - 1]:
                    self.distance(earlier, x, length - 2)
                for at, anchor in enumerate(anchors, 1):
                    bound = self.limit + min(index, length - index) + min(at, self.limit - at)
                    # Two different avoiding routes can use the same vertex.
                    self.distance(anchor, x, bound, lower=0)
            for i, j in combinations(range(length + 1), 2):
                key = tuple(sorted((ordered[i], ordered[j])))
                self.add(-trigger, self.value[key][j - i])
            context = [*marked, *anchors, *selected]
            for triple in combinations(context, 3):
                if triple not in self.eqsum:
                    self.triangle(triple, guard=(-trigger,))
            for quad in combinations(context, 4):
                if any(v in selected for v in quad):
                    self.quad(quad, guard=(-trigger,))
        return offset


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--size", type=int, default=8)
    parser.add_argument("--limit", type=int, default=3, choices=range(2, 8))
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--shared-anchors", action="store_true")
    args = parser.parse_args()
    if args.shared_anchors and not args.exact:
        parser.error("Shared anchors require knowing the distance of their two endpoints.")
    routes = LocalRoutes(args.size, args.limit, args.exact)
    offset = args.size
    anchor = ()
    if args.shared_anchors:
        offset = routes.witnesses((0, 1), offset, lengths=(args.limit,))
        anchor = tuple(range(args.size, offset))
    for pair in routes.pairs:
        if anchor and pair == (0, 1):
            continue
        offset = routes.witnesses(pair, offset, anchors=anchor if min(pair) <= 1 else ())
    with args.output.open("x", encoding="ascii", newline="\n") as f:
        routes.clauses.to_fp(f)
