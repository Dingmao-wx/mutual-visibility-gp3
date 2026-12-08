"""Exact SAT search for a mutually visible marked set in a gp <= 3 graph."""
import argparse
from itertools import combinations, permutations
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tmp" / "pylibs"))
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def encode(solver, n, diameter, size, use_marked_bound=False,
           marked_diameter=None, minimal_order=False, lex_distances=False,
           route_minimal=False, degree_cap=None, local_gp=False,
           metric_encoding=False, leaf_structure=False, degree_five_cycle=False,
           triangle_curvature=False, short_marked_geodesic=False,
           endpoint_distance=None, endpoint_near=False, max_leaves=3,
           triangle_or_bipartite=False, require_triangle=False, triangle_boundary=False,
           triangle_path_disks=False, bounded_degree_two=False, triangle_disk_limit=23,
           five_disk_shoulders=False, five_disk_port_pattern=False, leaf_intervals=True):
    pool = IDPool()
    truth = pool.id(("true",))
    solver.add_clause([truth])

    def and_lit(x, y):
        var = pool.id(("and", *sorted((x, y))))
        if var not in encoded:
            encoded.add(var)
            for clause in ([-var, x], [-var, y], [var, -x, -y]):
                solver.add_clause(clause)
        return var

    def equivalent_or(var, terms):
        for term in terms:
            solver.add_clause([var, -term])
        solver.add_clause([-var, *terms])

    def within(i, j, k):
        if i == j:
            return truth
        if k == 0:
            return -truth
        if k == diameter:
            return truth
        return pool.id(("d", min(i, j), max(i, j), k))

    def edge(i, j):
        return within(i, j, 1)

    def restricted(i, j, k):
        if k == 1:
            return edge(i, j)
        if i < size and j < size and i > j:
            i, j = j, i
        return pool.id(("r", i, j, k))

    encoded = set()
    pairs = list(combinations(range(n), 2))
    outer = range(size, n)
    if metric_encoding:
        for i, j in pairs:
            for k in range(1, diameter - 1):
                solver.add_clause([-within(i, j, k), within(i, j, k + 1)])

        for s in range(n):
            levels = [i for i in range(n) if i != s]
            for v, w in combinations(levels, 2):
                for a, b in ((v, w), (w, v)):
                    for k in range(1, diameter - 1):
                        solver.add_clause([-edge(v, w), -within(s, a, k), within(s, b, k + 1)])

            def step(a, b):
                var = pool.id(("down", s, a, b))
                if var not in encoded:
                    encoded.add(var)
                    solver.add_clause([-var, edge(a, b)])
                    # d(s,b)=d(s,a)+1, including the two boundary levels.
                    for k in range(diameter):
                        la, lb = within(s, a, k), within(s, b, k + 1)
                        if la != lb:
                            solver.add_clause([-var, -la, lb])
                            solver.add_clause([-var, la, -lb])
                return var

            for b in levels:
                solver.add_clause([edge(s, b), *(step(a, b) for a in levels if a != b)])
            if s >= size:
                continue
            reached = {a: pool.id(("reachable_avoiding", s, a)) for a in outer}
            for b in levels:
                terms = [edge(s, b)]
                terms.extend(and_lit(reached[a], step(a, b)) for a in outer if a != b)
                if b in reached:
                    terms.insert(0, -reached[b])
                solver.add_clause(terms)
    else:
        for k in range(2, diameter + 1):
            for i, j in pairs:
                terms = [within(i, j, k - 1)]
                terms.extend(and_lit(edge(i, v), within(v, j, k - 1))
                             for v in range(n) if v != i and v != j)
                equivalent_or(within(i, j, k), terms)
            for i in range(size):
                for j in range(i + 1, n):
                    if k == diameter and j >= size:
                        continue
                    terms = [restricted(i, j, k - 1)]
                    terms.extend(and_lit(restricted(i, v, k - 1), edge(v, j))
                                 for v in outer if v != j)
                    var = restricted(i, j, k)
                    equivalent_or(var, terms)
                    if j < size:
                        solver.add_clause([-within(i, j, k), var])

    def exact(i, j, k):
        return and_lit(within(i, j, k), -within(i, j, k - 1))

    between = {}
    marked_middle = {}
    for triple in combinations(range(n), 3):
        terms = []
        for j in triple:
            i, k = (v for v in triple if v != j)
            middle_terms = []
            for a in range(1, diameter):
                for b in range(1, diameter - a + 1):
                    middle_terms.append(and_lit(and_lit(exact(i, j, a), exact(j, k, b)),
                                                exact(i, k, a + b)))
            terms.extend(middle_terms)
            if short_marked_geodesic and triple[-1] < size:
                middle = pool.id(("marked_between", i, j, k))
                marked_middle[i, j, k] = middle
                equivalent_or(middle, middle_terms)
        between[triple] = pool.id(("between", *triple))
        equivalent_or(between[triple], terms)
    for quad in combinations(range(n), 4):
        solver.add_clause([between[t] for t in combinations(quad, 3)])
        if local_gp:
            # A clique of order four and four independent neighbors of a
            # common vertex are both general-position sets.
            pairs_in_quad = tuple(edge(i, j) for i, j in combinations(quad, 2))
            solver.add_clause([-e for e in pairs_in_quad])
            for v in range(n):
                if v not in quad:
                    solver.add_clause([*pairs_in_quad, *(-edge(v, i) for i in quad)])

    if short_marked_geodesic:
        def marked_between(a, b, c):
            return marked_middle[min(a, c), b, max(a, c)]

        for a, b, c, d, e in permutations(range(size), 5):
            if a < e:
                solver.add_clause([-marked_between(a, b, c), -marked_between(c, d, e),
                                   -marked_between(a, c, e)])

    if degree_cap is not None:
        for v in range(n):
            incident = [edge(v, u) for u in range(n) if u != v]
            for clause in CardEnc.atmost(incident, bound=degree_cap, vpool=pool,
                                        encoding=EncType.seqcounter).clauses:
                solver.add_clause(clause)

    if bounded_degree_two and n >= 15:
        degree_two = []
        ranks = []
        arriving = [[] for _ in range(n)]
        departing = [[] for _ in range(n)]
        for v in range(n):
            incident = [edge(v, u) for u in range(n) if v != u]
            thresholds = []
            for bound in (2, 3):
                enough = pool.id(("degree_threshold_chain", v, bound))
                for clause in CardEnc.atleast(incident, bound=bound, vpool=pool).clauses:
                    solver.add_clause([-enough, *clause])
                for clause in CardEnc.atmost(incident, bound=bound - 1, vpool=pool).clauses:
                    solver.add_clause([enough, *clause])
                thresholds.append(enough)
            exactly_two = and_lit(thresholds[0], -thresholds[1])
            degree_two.append(exactly_two)
            rank = [pool.id(("degree_two_rank", v, i)) for i in range(14)]
            ranks.append(rank)
            solver.add_clause([-exactly_two, *rank])
            for clause in CardEnc.atmost(rank, bound=1, vpool=pool).clauses:
                solver.add_clause(clause)

        for v, u in pairs:
            chain_edge = and_lit(edge(v, u), and_lit(degree_two[v], degree_two[u]))
            rising = pool.id(("degree_two_edge_rising", v, u))
            for start, finish, direction in ((v, u, rising), (u, v, -rising)):
                oriented = and_lit(chain_edge, direction)
                departing[start].append(oriented)
                arriving[finish].append(oriented)
                for before, after in zip(ranks[start], ranks[finish][1:]):
                    solver.add_clause([-oriented, -before, after])
                solver.add_clause([-oriented, -ranks[start][-1]])
        for choices in (*arriving, *departing):
            for clause in CardEnc.atmost(choices, bound=1, vpool=pool).clauses:
                solver.add_clause(clause)

    if degree_five_cycle:
        has_degree_five = [pool.id(("degree_five", v)) for v in range(n)]
        triangle_edges = {v: [] for v in range(n)}
        boundary_edges = {v: [] for v in range(n)}
        external_edges = {v: [] for v in range(n)}
        for v in range(n):
            incident = [edge(v, u) for u in range(n) if u != v]
            for clause in CardEnc.atmost(incident, bound=4, vpool=pool).clauses:
                solver.add_clause([has_degree_five[v], *clause])
            if triangle_curvature:
                for clause in CardEnc.atleast(incident, bound=5, vpool=pool).clauses:
                    solver.add_clause([-has_degree_five[v], *clause])
        for v, u in pairs:
            common = [and_lit(edge(v, w), edge(u, w))
                      for w in range(n) if w not in (v, u)]
            guard = -edge(v, u)
            for clause in CardEnc.atmost(common, bound=2, vpool=pool).clauses:
                solver.add_clause([guard, *clause])
            for clause in CardEnc.atleast(common, bound=2, vpool=pool).clauses:
                for root in (v, u):
                    solver.add_clause([guard, -has_degree_five[root], *clause])
            if triangle_curvature:
                some = pool.id(("common_neighbor", v, u))
                two = pool.id(("two_common_neighbors", v, u))
                equivalent_or(some, common)
                for clause in CardEnc.atleast(common, bound=2, vpool=pool).clauses:
                    solver.add_clause([-two, *clause])
                for clause in CardEnc.atmost(common, bound=1, vpool=pool).clauses:
                    solver.add_clause([two, *clause])
                in_triangle = and_lit(edge(v, u), some)
                external = and_lit(edge(v, u), -some)
                open_side = and_lit(edge(v, u), -two)
                for root in (v, u):
                    triangle_edges[root].append(in_triangle)
                    external_edges[root].append(external)
                    boundary_edges[root].append(open_side)
        if triangle_curvature:
            # Triangle components are disjoint on vertices and each has at least three.
            colors = [[pool.id(("triangle_component", v, c)) for c in range(n // 3)]
                      for v in range(n)]
            interior_degree_four = []
            for v in range(n):
                in_surface = pool.id(("in_triangle_surface", v))
                has_open_side = pool.id(("noninterior_surface_vertex", v))
                equivalent_or(in_surface, triangle_edges[v])
                equivalent_or(in_surface, colors[v])
                equivalent_or(has_open_side, boundary_edges[v])
                if triangle_path_disks:
                    solver.add_clause([-in_surface, has_open_side])
                for a, b in combinations(colors[v], 2):
                    solver.add_clause([-a, -b])
                interior_degree_four.append(
                    and_lit(and_lit(in_surface, -has_open_side), -has_degree_five[v]))
            for v, u in pairs:
                in_triangle = and_lit(edge(v, u), pool.id(("common_neighbor", v, u)))
                for a, b in zip(colors[v], colors[u]):
                    solver.add_clause([-in_triangle, -a, b])
            if triangle_path_disks:
                for triple in combinations(range(n), 3):
                    faces = list(combinations(triple, 2))
                    solver.add_clause([*(-edge(v, u) for v, u in faces),
                                       *(-pool.id(("two_common_neighbors", v, u)) for v, u in faces)])
            for c in range(n // 3):
                if triangle_path_disks and n > triangle_disk_limit:
                    for clause in CardEnc.atmost([colors[v][c] for v in range(n)],
                                                bound=triangle_disk_limit, vpool=pool).clauses:
                        solver.add_clause(clause)
                charges = []
                for v in range(n):
                    color = colors[v][c]
                    charges.append(and_lit(color, has_degree_five[v]))
                    inner_four = and_lit(color, interior_degree_four[v])
                    # Count an interior degree-four vertex twice.
                    copy = pool.id(("second_curvature_unit", v, c))
                    solver.add_clause([-copy, inner_four])
                    solver.add_clause([copy, -inner_four])
                    charges.extend((inner_four, copy))
                    charges.extend(and_lit(color, e) for e in external_edges[v])
                for clause in CardEnc.atmost(charges, bound=6, vpool=pool).clauses:
                    solver.add_clause(clause)

    if triangle_or_bipartite or require_triangle:
        if triangle_curvature:
            triangle_indicators = [pool.id(("in_triangle_surface", v)) for v in range(n)]
        else:
            triangle_indicators = [
                and_lit(and_lit(edge(a, b), edge(a, c)), edge(b, c))
                for a, b, c in combinations(range(n), 3)
            ]
        has_triangle = pool.id(("has_triangle",))
        equivalent_or(has_triangle, triangle_indicators)
        if require_triangle:
            solver.add_clause([has_triangle])

    if triangle_boundary:
        surface_degree_three = []
        surface_degree_four = []
        full_degree = []
        for v in range(n):
            incident = [edge(v, u) for u in range(n) if u != v]
            in_surface = pool.id(("in_triangle_surface", v))
            for clause in CardEnc.atleast(incident, bound=3, vpool=pool).clauses:
                solver.add_clause([-in_surface, *clause])

            degree_at_least_four = pool.id(("degree_at_least_four", v))
            for clause in CardEnc.atleast(incident, bound=4, vpool=pool).clauses:
                solver.add_clause([-degree_at_least_four, *clause])
            for clause in CardEnc.atmost(incident, bound=3, vpool=pool).clauses:
                solver.add_clause([degree_at_least_four, *clause])
            full_degree.append(degree_at_least_four)

            surface_edges_at_least_three = pool.id(("surface_edges_at_least_three", v))
            for clause in CardEnc.atleast(triangle_edges[v], bound=3, vpool=pool).clauses:
                solver.add_clause([-surface_edges_at_least_three, *clause])
            for clause in CardEnc.atmost(triangle_edges[v], bound=2, vpool=pool).clauses:
                solver.add_clause([surface_edges_at_least_three, *clause])
            surface_degree_three.append(and_lit(surface_edges_at_least_three, -degree_at_least_four))
            if five_disk_port_pattern:
                solver.add_clause([-degree_at_least_four, surface_edges_at_least_three])
            if five_disk_shoulders:
                four = pool.id(("surface_edges_at_least_four", v))
                for clause in CardEnc.atleast(triangle_edges[v], bound=4, vpool=pool).clauses:
                    solver.add_clause([-four, *clause])
                for clause in CardEnc.atmost(triangle_edges[v], bound=3, vpool=pool).clauses:
                    solver.add_clause([four, *clause])
                surface_degree_four.append(four)
        for v, u in pairs:
            in_triangle = and_lit(edge(v, u), pool.id(("common_neighbor", v, u)))
            solver.add_clause([-in_triangle, -surface_degree_three[v], -surface_degree_three[u]])
            if five_disk_shoulders:
                two_faces = pool.id(("two_common_neighbors", v, u))
                for center, shoulder in ((v, u), (u, v)):
                    solver.add_clause([-edge(v, u), -two_faces, -surface_degree_four[center],
                                       full_degree[shoulder]])

        if five_disk_port_pattern:
            def two_faces(a, b):
                return pool.id(("two_common_neighbors", min(a, b), max(a, b)))

            def external(a, b):
                common = pool.id(("common_neighbor", min(a, b), max(a, b)))
                return and_lit(edge(a, b), -common)

            for a, b in pairs:
                shoulder_pair = pool.id(("five_disk_shoulder_pair", a, b))
                possible_centers = []
                outside_pair = [v for v in range(n) if v not in (a, b)]
                for center in outside_pair:
                    arm_a = and_lit(edge(center, a), two_faces(center, a))
                    arm_b = and_lit(edge(center, b), two_faces(center, b))
                    possible_centers.append(and_lit(surface_degree_four[center], and_lit(arm_a, arm_b)))
                equivalent_or(shoulder_pair, possible_centers)
                for left in outside_pair:
                    for right in outside_pair:
                        clause = [-shoulder_pair, -external(a, left), -external(b, right)]
                        if left != right:
                            clause.append(edge(left, right))
                        solver.add_clause(clause)

    if triangle_or_bipartite:
        colors = [pool.id(("bipartite_color", v)) for v in range(n)]
        solver.add_clause([-colors[0]])
        for a, b in pairs:
            solver.add_clause([has_triangle, -edge(a, b), colors[a], colors[b]])
            solver.add_clause([has_triangle, -edge(a, b), -colors[a], -colors[b]])

    if leaf_structure:
        leaves = []
        supports = {v: [] for v in outer}
        for a in range(size):
            leaf = pool.id(("leaf", a))
            leaves.append(leaf)
            incident = [edge(a, v) for v in range(n) if v != a]
            two_incident = [and_lit(e, f) for e, f in combinations(incident, 2)]
            equivalent_or(-leaf, two_incident)
            for v in range(size):
                if v != a:
                    solver.add_clause([-leaf, -edge(a, v)])
            for v in outer:
                support = and_lit(leaf, edge(a, v))
                supports[v].append(support)
                neighbors = [edge(v, z) for z in range(n) if z not in (a, v)]
                solver.add_clause([-support, *(and_lit(e, f) for e, f in combinations(neighbors, 2))])
        for clause in CardEnc.atmost(leaves, bound=max_leaves, vpool=pool).clauses:
            solver.add_clause(clause)
        if triangle_or_bipartite:
            for leaf in leaves:
                solver.add_clause([-leaf, has_triangle])
        for ts in supports.values():
            for a, b in combinations(ts, 2):
                solver.add_clause([-a, -b])
        if max_leaves == 3 and leaf_intervals:
            for leaf_triple in combinations(range(size), 3):
                guard = [-leaves[a] for a in leaf_triple]
                for x in range(size):
                    if x in leaf_triple:
                        continue
                    sides = [between[tuple(sorted((a, x, b)))] for a, b in combinations(leaf_triple, 2)]
                    for a, b, c in [(0, 1, 2), (0, 2, 1), (1, 2, 0)]:
                        solver.add_clause([*guard, -sides[a], -sides[b], sides[c]])

    if use_marked_bound:
        # The separately certified 8-point distance-profile obstruction
        # forces at least one marked pair to have distance >= 3.
        solver.add_clause([-within(i, j, 2) for i, j in combinations(range(size), 2)])

    if marked_diameter is not None:
        route = [0, *range(size, size + marked_diameter - 1), 1]
        solver.add_clause([exact(0, 1, marked_diameter)])
        for i, j in zip(route, route[1:]):
            solver.add_clause([edge(i, j)])
        for i, j in combinations(range(size), 2):
            solver.add_clause([within(i, j, marked_diameter)])

    if route_minimal:
        off_route = sorted(set(range(n)) - set(route))
        unmarked_off = [v for v in off_route if v >= size]

        def propagate(vertices, seeds, key):
            reached = {}
            for v in vertices:
                reached[v] = pool.id(("route_reach", key, 0, v))
                equivalent_or(reached[v], [edge(v, u) for u in seeds])
            for k in range(1, len(vertices)):
                next_reached = {}
                for v in vertices:
                    next_reached[v] = pool.id(("route_reach", key, k, v))
                    terms = [reached[v]]
                    terms.extend(and_lit(edge(v, u), reached[u]) for u in vertices if u != v)
                    equivalent_or(next_reached[v], terms)
                reached = next_reached
            return reached

        # Components wholly off the path and disjoint from the marked
        # vertices are deletable, keeping the path as an isometric substitute.
        for var in propagate(unmarked_off, range(2, size), "marks").values():
            solver.add_clause([var])
        # Every internal edge of the fixed path must have an off-path bypass.
        # Its endpoints are unmarked, so otherwise it is a contractible bridge.
        for cut in range(1, len(route) - 2):
            reached = propagate(off_route, route[:cut + 1], cut)
            crossings = [and_lit(reached[v], edge(v, w))
                         for v in off_route for w in route[cut + 1:]]
            solver.add_clause(crossings)

    if minimal_order:
        # If every nonadjacent neighbor pair can bypass v in two steps
        # through another unmarked vertex, removing v preserves all distances
        # and the marked visibility condition. A smallest witness forbids this.
        for v in outer:
            needed = []
            for i, j in pairs:
                if v in (i, j):
                    continue
                z = pool.id(("needed", v, i, j))
                terms = [edge(v, i), edge(v, j), -edge(i, j)]
                terms.extend(-and_lit(edge(w, i), edge(w, j))
                             for w in outer if w not in (v, i, j))
                for term in terms:
                    solver.add_clause([-z, term])
                needed.append(z)
            solver.add_clause(needed)

    # The encoding uses gp <= 3. For a satisfying graph, verify a
    # general-position triple independently before using gp = 3.
    # Within each marked class, order vertices by adjacency to vertex 0.
    groups = ((range(1, size), outer) if marked_diameter is None else
              (range(2, size), range(size + marked_diameter - 1, n)))
    for group in groups:
        for a, b in zip(group, list(group)[1:]):
            if not lex_distances:
                solver.add_clause([edge(0, a), -edge(0, b)])
                continue
            for k in range(1, diameter):
                solver.add_clause([within(0, a, k), -within(0, b, k)])
            equal = pool.id(("distance_tie", a, b))
            equivalent_or(equal, [and_lit(exact(0, a, k), exact(0, b, k))
                                   for k in range(1, diameter + 1)])
            for k in range(1, diameter):
                solver.add_clause([-equal, within(1, a, k), -within(1, b, k)])
    if lex_distances:
        # Reverse the distinguished path when necessary to make 0 the endpoint
        # closer to the remaining marked set. The first free marked label is 2.
        for v in range(2, size):
            for k in range(1, diameter):
                solver.add_clause([within(0, 2, k), -within(1, v, k)])
    if endpoint_distance is not None:
        solver.add_clause([exact(0, 2, endpoint_distance)])
    if endpoint_near:
        solver.add_clause([within(0, 2, marked_diameter // 2)])
    return {pair: edge(*pair) for pair in pairs}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("diameter", type=int)
    parser.add_argument("lo", type=int)
    parser.add_argument("hi", type=int)
    parser.add_argument("--size", type=int, default=8)
    parser.add_argument("--budget", type=int, default=100_000)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--dimacs", action="store_true")
    parser.add_argument("--use-marked-bound", action="store_true")
    parser.add_argument("--marked-diameter", type=int)
    parser.add_argument("--minimal-order", action="store_true")
    parser.add_argument("--lex-distances", action="store_true")
    parser.add_argument("--route-minimal", action="store_true")
    parser.add_argument("--degree-cap", type=int)
    parser.add_argument("--local-gp", action="store_true")
    parser.add_argument("--metric-encoding", action="store_true")
    parser.add_argument("--leaf-structure", action="store_true")
    parser.add_argument("--max-leaves", type=int, choices=(2, 3), default=3)
    parser.add_argument("--triangle-or-bipartite", action="store_true")
    parser.add_argument("--require-triangle", action="store_true")
    parser.add_argument("--triangle-boundary", action="store_true")
    parser.add_argument("--triangle-path-disks", action="store_true")
    parser.add_argument("--bounded-degree-two", action="store_true")
    disk_bounds = parser.add_mutually_exclusive_group()
    disk_bounds.add_argument("--short-triangle-disks", dest="triangle_disk_limit", action="store_const", const=17)
    disk_bounds.add_argument("--six-vertex-disks", dest="triangle_disk_limit", action="store_const", const=6)
    disk_bounds.add_argument("--five-vertex-disks", dest="triangle_disk_limit", action="store_const", const=5)
    disk_bounds.add_argument("--four-vertex-disks", dest="triangle_disk_limit", action="store_const", const=4)
    parser.set_defaults(triangle_disk_limit=23)
    parser.add_argument("--five-disk-shoulders", action="store_true")
    parser.add_argument("--five-disk-port-pattern", action="store_true")
    parser.add_argument("--degree-five-cycle", action="store_true")
    parser.add_argument("--triangle-curvature", action="store_true")
    parser.add_argument("--short-marked-geodesic", action="store_true")
    parser.add_argument("--endpoint-distance", type=int)
    parser.add_argument("--endpoint-near", action="store_true")
    args = parser.parse_args()
    if not (2 <= args.diameter and 3 <= args.size <= args.lo <= args.hi):
        parser.error("Require 2 <= diameter and 3 <= size <= lo <= hi.")
    if args.use_marked_bound and args.size < 8:
        parser.error("The marked distance bound requires a marked set of size at least eight.")
    if args.marked_diameter is not None and not (
        2 <= args.marked_diameter <= args.diameter and
        args.size + args.marked_diameter - 1 <= args.lo
    ):
        parser.error("The fixed avoiding route must fit in the graph and the diameter bound.")
    if args.lex_distances and args.marked_diameter is None:
        parser.error("Lexicographic sorting uses both labelled endpoints of the fixed route.")
    if args.route_minimal and (args.marked_diameter is None or not args.minimal_order):
        parser.error("Route minimality requires a fixed marked diameter and minimum order.")
    if args.endpoint_distance is not None and (
        not args.lex_distances or not 1 <= args.endpoint_distance <= args.marked_diameter
    ):
        parser.error("The endpoint split requires lexicographic sorting and a positive distance within the marked diameter.")
    if args.endpoint_near and (not args.lex_distances or args.size < 8):
        parser.error("The endpoint-near bound requires lexicographic sorting and at least eight marks.")
    if args.degree_cap is not None and args.degree_cap < 2:
        parser.error("This graph search requires a degree cap of at least two.")
    if args.leaf_structure and (not args.minimal_order or args.size < 8):
        parser.error("The leaf structure constraint uses minimality and at least eight marks.")
    if args.max_leaves == 2 and not args.leaf_structure:
        parser.error("The two-leaf bound requires the minimum-witness leaf constraints.")
    if (args.triangle_or_bipartite or args.require_triangle) and args.size < 8:
        parser.error("The triangle reductions require at least eight marks.")
    if args.triangle_or_bipartite and args.require_triangle:
        parser.error("Choose one triangle reduction.")
    if args.triangle_boundary and not args.triangle_curvature:
        parser.error("The triangle boundary reduction requires triangle curvature.")
    if args.triangle_path_disks and (not args.triangle_curvature or args.degree_cap != 4):
        parser.error("The triangle path reduction requires triangle curvature and a degree cap of four.")
    if args.bounded_degree_two and (not args.minimal_order or args.size < 8):
        parser.error("The degree-two path reduction requires minimum order and at least eight marks.")
    if args.triangle_disk_limit < 23 and not args.triangle_path_disks:
        parser.error("The shortened disk bound requires triangle path disks.")
    if args.triangle_disk_limit <= 6 and (not args.minimal_order or args.size < 8):
        parser.error("The four- to six-vertex disk bounds require minimum order and at least eight marks.")
    if args.five_disk_shoulders and (args.triangle_disk_limit != 5 or not args.triangle_boundary):
        parser.error("The five-disk shoulders constraint requires the five-vertex bound and triangle boundary.")
    if args.five_disk_port_pattern and not args.five_disk_shoulders:
        parser.error("The port pattern requires the five-disk shoulders constraint.")
    if args.degree_five_cycle and (
        not args.minimal_order or args.size < 8 or args.degree_cap not in (4, 5)
    ):
        parser.error("The neighborhood reduction requires minimum order, eight marks, and a degree cap of four or five.")
    if args.triangle_curvature and not args.degree_five_cycle:
        parser.error("The triangle surface curvature bound requires the degree-five neighborhood reduction.")
    with args.output.open("x", encoding="utf-8") as log:
        for n in range(args.lo, args.hi + 1):
            start = monotonic()
            if args.dimacs:
                formula = CNF()

                class Writer:
                    add_clause = staticmethod(formula.append)

                encode(Writer(), n, args.diameter, args.size, args.use_marked_bound,
                       args.marked_diameter, args.minimal_order, args.lex_distances,
                       args.route_minimal, args.degree_cap, args.local_gp,
                       args.metric_encoding, args.leaf_structure, args.degree_five_cycle,
                       args.triangle_curvature, args.short_marked_geodesic,
                       args.endpoint_distance, args.endpoint_near, args.max_leaves,
                       args.triangle_or_bipartite, args.require_triangle, args.triangle_boundary,
                       args.triangle_path_disks, args.bounded_degree_two, args.triangle_disk_limit,
                       args.five_disk_shoulders, args.five_disk_port_pattern)
                suffix = f"-m{args.marked_diameter}" if args.marked_diameter is not None else ""
                if args.minimal_order:
                    suffix += "-minimal"
                if args.lex_distances:
                    suffix += "-lex"
                if args.route_minimal:
                    suffix += "-route"
                if args.degree_cap is not None:
                    suffix += f"-deg{args.degree_cap}"
                if args.local_gp:
                    suffix += "-local"
                if args.metric_encoding:
                    suffix += "-metric"
                if args.leaf_structure:
                    suffix += "-leaves"
                if args.degree_five_cycle:
                    suffix += "-pentagonal"
                if args.triangle_curvature:
                    suffix += "-curvature"
                if args.short_marked_geodesic:
                    suffix += "-geodesic"
                if args.endpoint_distance is not None:
                    suffix += f"-endpoint{args.endpoint_distance}"
                if args.endpoint_near:
                    suffix += "-endpointnear"
                if args.max_leaves == 2:
                    suffix += "-twoleaves"
                if args.triangle_or_bipartite:
                    suffix += "-triangleorbipartite"
                if args.require_triangle:
                    suffix += "-triangle"
                if args.triangle_boundary:
                    suffix += "-triboundary"
                if args.triangle_path_disks:
                    suffix += "-tripath"
                if args.bounded_degree_two:
                    suffix += "-shortchains"
                if args.triangle_disk_limit < 23:
                    suffix += f"-strip{args.triangle_disk_limit}"
                if args.five_disk_shoulders:
                    suffix += "-shoulders"
                if args.five_disk_port_pattern:
                    suffix += "-ports"
                path = args.output.parent / f"d{args.diameter}-n{n}-s{args.size}{suffix}.cnf"
                with path.open("x", encoding="ascii", newline="\n") as cnf_file:
                    formula.to_fp(cnf_file)
                log.write(json.dumps(dict(n=n, cnf=path.name)) + "\n")
                continue
            with Solver(name=args.solver) as solver:
                edges = encode(solver, n, args.diameter, args.size, args.use_marked_bound,
                               args.marked_diameter, args.minimal_order, args.lex_distances,
                               args.route_minimal, args.degree_cap, args.local_gp,
                               args.metric_encoding, args.leaf_structure, args.degree_five_cycle,
                               args.triangle_curvature, args.short_marked_geodesic,
                               args.endpoint_distance, args.endpoint_near, args.max_leaves,
                               args.triangle_or_bipartite, args.require_triangle, args.triangle_boundary,
                               args.triangle_path_disks, args.bounded_degree_two, args.triangle_disk_limit,
                               args.five_disk_shoulders, args.five_disk_port_pattern)
                solver.conf_budget(args.budget)
                result = solver.solve_limited()
                record = dict(n=n, D=args.diameter, size=args.size,
                              solver=args.solver, budget=args.budget,
                              marked_bound=args.use_marked_bound,
                              marked_diameter=args.marked_diameter,
                              minimal_order=args.minimal_order,
                              lex_distances=args.lex_distances,
                              route_minimal=args.route_minimal,
                              degree_cap=args.degree_cap, local_gp=args.local_gp,
                              metric_encoding=args.metric_encoding, leaf_structure=args.leaf_structure,
                              degree_five_cycle=args.degree_five_cycle,
                              triangle_curvature=args.triangle_curvature,
                              short_marked_geodesic=args.short_marked_geodesic,
                              endpoint_distance=args.endpoint_distance,
                              endpoint_near=args.endpoint_near,
                              max_leaves=args.max_leaves,
                              triangle_or_bipartite=args.triangle_or_bipartite,
                              require_triangle=args.require_triangle,
                              triangle_boundary=args.triangle_boundary,
                              triangle_path_disks=args.triangle_path_disks,
                              bounded_degree_two=args.bounded_degree_two,
                              short_triangle_disks=args.triangle_disk_limit == 17,
                              triangle_disk_limit=args.triangle_disk_limit,
                              five_disk_shoulders=args.five_disk_shoulders,
                              five_disk_port_pattern=args.five_disk_port_pattern,
                              sat=result, seconds=round(monotonic() - start, 2),
                              **solver.accum_stats())
                if result:
                    model = set(solver.get_model())
                    record["edges"] = [pair for pair, var in edges.items() if var in model]
                    record["visible"] = list(range(args.size))
                line = json.dumps(record)
                print(line, flush=True)
                log.write(line + "\n")
                log.flush()
                if result:
                    break


if __name__ == "__main__":
    main()
