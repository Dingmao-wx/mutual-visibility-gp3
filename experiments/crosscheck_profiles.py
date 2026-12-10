"""Independent integer-matrix checks for all TriangleDiskPorts native tables."""
from functools import cache
from itertools import combinations, product


def check(name, condition):
    if not condition:
        raise ValueError(f"Failed: TriangleDiskPorts.{name}")
    print(f"PASS TriangleDiskPorts.{name}", flush=True)


def matrix(n, distance):
    return tuple(tuple(0 if a == b else distance(min(a, b), max(a, b))
                       for b in range(n)) for a in range(n))


def triangle(a, b, c, strict=False):
    x, y, z = sorted((a, b, c))
    return x + y > z if strict else x + y >= z


def strict(d, triple):
    return triangle(*(d[a][b] for a, b in combinations(triple, 2)), strict=True)


def has_four(d):
    strict_faces = {t for t in combinations(range(len(d)), 3) if strict(d, t)}
    return any(all(t in strict_faces for t in combinations(q, 3))
               for q in combinations(range(len(d)), 4))


def admissible(d):
    return all(triangle(d[a][b], d[a][c], d[b][c])
               for a, b, c in combinations(range(len(d)), 3)) and not has_four(d)


def extend(d, row):
    return tuple(line + (x,) for line, x in zip(d, row)) + (row + (0,),)


def allowed_extension(d, row):
    return (all(triangle(d[a][b], row[a], row[b]) for a, b in combinations(range(len(d)), 2))
            and not any(strict(d, t) and all(triangle(d[a][b], row[a], row[b], strict=True)
                                             for a, b in combinations(t, 2))
                        for t in combinations(range(len(d)), 3)))


GRID_EDGES = ((0, 1), (0, 2), (1, 3), (2, 3))
CROSS = ((0, 2), (0, 3), (1, 2), (1, 3))


def port_matrix(cross):
    return matrix(4, lambda a, b: cross[CROSS.index((a, b))] if (a, b) in CROSS else 1)


def strip_matrix(n, port, row, triangular):
    indices = {v: i for i, v in enumerate((0, 1, n - 2, n - 1))}
    def distance(a, b):
        if b == n:
            return row[indices[a]] if a in indices else 100
        inside = (b - a + 1)//2 if triangular else b//2 - a//2 + abs(b%2 - a%2)
        return min(inside, port[indices[a]][indices[b]]) if a in indices and b in indices else inside
    d = [list(line) for line in matrix(n + 1, distance)]
    for v in indices:
        for a, b in product(range(n + 1), repeat=2):
            d[a][b] = min(d[a][b], d[a][v] + d[v][b])
    return d


def unresolved(n, cross, row, triangular=True, neighbor_degrees=None):
    port = port_matrix(cross)
    if not all(triangle(port[a][b], row[a], row[b]) for a, b in combinations(range(4), 2)):
        return False
    if neighbor_degrees is not None:
        if 1 not in row or any(x == 1 and deg >= 4 for x, deg in zip(row, neighbor_degrees)):
            return False
        if any(port[a][b] == row[a] == row[b] == 1 for a, b in combinations(range(4), 2)):
            return False
    return not has_four(strip_matrix(n, port, row, triangular))


def check_midpoints():
    outcomes = {(7, True): set(), (8, True): set(), (8, False): set()}
    for m in range(1, 10):
        crosses = (c for c in product(range(m, m + 3), repeat=4)
                   if min(c) == m and all(abs(c[i] - c[j]) <= 1 for i, j in GRID_EDGES))
        for c in crosses:
            for lo, hi in product(((0, 0), (0, 1), (1, 0)), repeat=2):
                d = tuple(m//2 + x for x in lo) + tuple((m + 1)//2 + x for x in hi)
                for n, triangular in outcomes:
                    if unresolved(n, c, d, triangular=triangular):
                        outcomes[n, triangular].add(c)
    check("eight_midpoints", not outcomes[8, True])
    check("ordinary_four_midpoints", not outcomes[8, False])
    check("seven_midpoints", all(c in {(1,2,2,1),(1,2,2,3),(3,2,2,1)}
                                 or any(c[i] == c[j] == 1 for i,j in GRID_EDGES)
                                 for c in outcomes[7, True]))
    def neighbor_rows(c, degree):
        return [row for row in product(range(1,5), repeat=4)
                if unresolved(7, c, row, neighbor_degrees=degree)]
    check("seven_double_edge_neighbors", not neighbor_rows((1,2,2,1),(3,4,4,3)))
    check("seven_single_edge_neighbors", neighbor_rows((1,2,2,3),(3,3,4,2)) == [(2,1,3,4),(3,4,2,1)])
    check("seven_external_bridge", all(has_four(strip_matrix(7,port_matrix((1,2,2,3)),row,True))
                                       for row in ((2,1,2,1),(2,1,3,2),(3,2,2,1))))


def strip(n, end):
    return matrix(n, lambda a,b: end if b-a == 5 else (b-a+1)//2)


def possible(d, row, h):
    new = tuple(h+x for x in row)
    return all(d[a][b] <= new[a]+new[b] and not d[a][b] == new[a] == new[b] == 1
               for a,b in combinations(range(len(d)),2)) and not has_four(extend(d,new))


def profiles(n, end, h):
    d = strip(n, end)
    ports = (0,1,n-2,n-1)
    for p in product(range(4),repeat=4):
        if 0 not in p:
            continue
        row = tuple(min(x+d[a][v] for x,a in zip(p,ports)) for v in range(n))
        if tuple(row[v] for v in ports) == p and possible(d,row,h):
            yield row


def check_six():
    left = [(0,1,1,2,2,3)] + [(a,0,1,1,2,b) for a,b in product(range(2),(1,2))]
    right = [r[::-1] for r in left]
    middle = (1,0,1,1,0,1)
    check("SixVertices.distance_two_neighbors", not list(profiles(6,2,1)))
    check("SixVertices.chord_ears_have_no_external_neighbor", all(r[0] and r[-1] for r in profiles(6,1,1)))
    check("SixVertices.chord_unequal_by_one", all(not possible(strip(6,1),r,h)
          for r,h in product(((1,0,1,1,1,2),(2,1,1,1,0,1)),(1,2))))
    check("SixVertices.strip_profiles", all(r in left+right+[middle]
          for h in (1,2) for r in profiles(6,3,h)))
    def joins(p,q):
        return any(all(abs(a-b+delta)<=1 for a,b in zip(p,q)) for delta in (-1,0,1))
    check("SixVertices.no_direct_join", not any(joins(p,q) for p,q in product(left,right)))
    check("SixVertices.left_ear_has_no_join_to_shared", not joins(left[0],middle))


FIVE = ((0,0,1,1,2),(0,1,1,0,1),(0,1,1,2,1),(0,1,1,2,2),(1,0,1,0,1),(1,0,1,1,0),
        (1,0,1,1,2),(1,2,1,1,0),(2,1,1,0,0),(2,1,1,0,1),(2,2,1,1,0))
DIAMOND = ((0,0,1,0),(0,0,1,1),(0,1,0,0),(0,1,0,1),(0,1,1,0),(0,1,1,2),
           (1,0,0,1),(1,0,1,0),(1,0,1,1),(1,1,0,0),(1,1,0,1),(2,1,1,0))
TRIANGLE = ((0,1,1),(1,0,1),(1,1,0),(0,0,1),(0,1,0),(1,0,0))


def seed(core, entry_rows, ext):
    n = len(core)
    entries = dict(zip(combinations(range(len(entry_rows)),2),ext))
    def distance(a,b):
        if b<n:
            return core[a][b]
        if a<n:
            return 1+entry_rows[b-n][a]
        return entries[a-n,b-n]
    return matrix(n+len(entry_rows),distance)


def seed_ext(core, rows, values):
    return [ext for ext in product(values, repeat=len(rows)*(len(rows)-1)//2)
            if admissible(seed(core,rows,ext))]


def extensions(d, row, h, domains):
    prefix = tuple(h+x for x in row)
    candidates = (prefix+tail for tail in product(*domains))
    return tuple(new for new in candidates if allowed_extension(d, new))


def can_join(d, xs, ys, distance=1, equal_only=False):
    for x,y in product(xs,ys):
        if not all(triangle(a,b,distance) for a,b in zip(x,y)):
            continue
        full=extend(extend(d,x),y+(distance,))
        a,b = len(d),len(d)+1
        if not any((not equal_only or x[i] == y[i] and x[j] == y[j])
                   and all(strict(full,t) for t in combinations((i,j,a,b),3))
                   for i,j in combinations(range(len(d)),2)):
            return True
    return False


def check_five():
    core = strip(5,2)
    seeds = [(a,b,e) for a,b in product((2,3),(7,10))
             for e in seed_ext(core,[FIVE[i] for i in (a,6,9,b)],range(1,5))]
    expected = [(a,b,(3,4,j,1,4,3)) for a,b in product((2,3),(7,10))
                for j in ((1,3) if (a,b)==(2,7) else (2,3,4) if (a,b)==(3,10) else (2,3))]
    check("FiveVertices.strip_profiles", all(r in FIVE for h in (1,2) for r in profiles(5,2,h)))
    check("FiveVertices.port_neighbors", seeds == expected)
    rail = (1,2,0,0,4,1,1,3,2,2,3)
    ear = {0,3}
    rows = (0,2,3,4,6,7,8,9,10)
    @cache
    def d(s):
        a,b,e = s
        return seed(core,[FIVE[i] for i in (a,6,9,b)],e)
    @cache
    def ext(s,r,h):
        row = FIVE[r]
        domains = [(h-1,) if rail[r]==i else range(h+row[v]-1,h+row[v]+2)
                   for i,v in enumerate((0,1,3,4))]
        return extensions(d(s),row,h,domains)
    check("FiveVertices.port_extension_restrictions", all(not ext(s,1,h) and not ext(s,5,h)
          and (not ext(s,4,h) or s[:2]==(3,10) and s[2][2]==4) for s,h in product(seeds,(2,3,4))))
    check("FiveVertices.no_ear_shoulder_edge_at_first_layer", all(x[5+i]!=1
          for s,r,i in product(seeds,rows,range(4)) if (rail[r] in ear)!=(i in ear) for x in ext(s,r,2)))
    check("FiveVertices.no_ear_shoulder_edge_at_higher_layers", all(
          not can_join(d(s),ext(s,a,h),ext(s,b,h+off),equal_only=True)
          for s,a,b,h,off in product(seeds,rows,rows,(2,3,4),(0,1)) if (rail[a] in ear)!=(rail[b] in ear)))


def check_diamond():
    core = matrix(4,lambda a,b:2 if b-a==3 else 1)
    def rows(types):
        return tuple(DIAMOND[i] for i in types)
    def seeds(types):
        return seed_ext(core,rows(types),range(1,5))
    check("Diamond.local_profiles", all(p in DIAMOND for p,h in product(product(range(3),repeat=4),(1,2))
          if 0 in p and (h == 2 or all(not (core[a][b] == 1 and p[a] == p[b] == 0)
                                      for a,b in combinations(range(4),2)))
          and allowed_extension(core,tuple(h+x for x in p))))
    check("Diamond.two_shoulders_excluded", not seeds((4,8,10)) and not seeds((5,8,10,11)))
    types = (5,8,11)
    options = seeds(types)
    check("Diamond.distinct_ears_seed", options == [(1,4,3),(2,4,2),(2,4,3),(3,4,1),(3,4,2),(3,4,3)])
    @cache
    def d(kinds,s):
        return seed(core,rows(kinds),s)
    @cache
    def ext(kinds,s,r,h):
        row = DIAMOND[r]
        components = (range(3),range(1,4))
        def near(p,component):
            return tuple(v for v in component if p[v]==min(p[i] for i in component))
        domains = []
        for v,q in zip((0,1,3),rows(kinds)):
            restrictions = {abs(h+row[a[0]]-1-q[a[0]]) for c in components
                            if (a:=near(row,c))==near(q,c)}
            domains.append([g for g in range(h+row[v]-1,h+row[v]+2) if not restrictions-{g}])
        return extensions(d(kinds,s),row,h,domains)
    check("Diamond.shared_ear_excludes_joint_shoulder", not any(ext((4,8),s,0,h)
          for s,h in product(seeds((4,8)),(2,3,4))))
    check("Diamond.distinct_ear_profiles", not any(ext(types,s,r,h)
          for s,h,r in product(options,(2,3,4),range(12)) if DIAMOND[r][2]==1 and r not in (1,4,5,7,8,11)))
    check("Diamond.no_later_joint_ear_type", not any(ext(types,s,4,2) for s in options) and
          not any(can_join(d(types,s),ext(types,s,r,h),ext(types,s,4,h+1))
                  for s,r,h in product(options,(5,11),(2,3,4))))
    check("Diamond.double_track_start_distance_ne_two", not any(
          can_join(d(types,s),ext(types,s,1,h),ext(types,s,7,h),distance=2)
          for s,h in product(options,(2,3,4))))


def check_triangle():
    core = matrix(3,lambda a,b:1)
    @cache
    def d(s):
        return seed(core,TRIANGLE[:3],s)
    @cache
    def ext(s,r,h):
        row = TRIANGLE[r]
        domains = [(h-1,) if i==r else range(h+v-1,h+v+2) for i,v in enumerate(row)]
        return extensions(d(s),row,h,domains)
    options = list(dict.fromkeys(tuple(sorted(s)) for s in seed_ext(core,TRIANGLE[:3],range(1,4))))
    check("SingleTriangle.possible_seed_patterns", options == [(1,1,1),(1,1,2),(1,2,3),(1,3,3),(2,3,3),(3,3,3)])
    check("SingleTriangle.extension_when_two_seed_vertices_are_close", not any(ext(s,r,h)
          for s,r,h in product(((1,1,2),(1,2,3)),(0,5),(2,3,4))))
    side = {0,1,3}
    separated = ((1,3,3),(2,3,3))
    check("SingleTriangle.separated_third_branch", all(x[3+i]!=1
          for s,r,i in product(separated,range(6),range(3)) if (r in side)!=(i in side) for x in ext(s,r,2))
          and not any(can_join(d(s),ext(s,a,h),ext(s,b,h+off),equal_only=True)
          for s,a,b,h,off in product(separated,range(6),range(6),(2,3,4),(0,1)) if (a in side)!=(b in side)))
    check("SingleTriangle.distant_seed_at_height_two", all(any(x[3+i]==4 for i in range(3) if i!=r)
          for r in range(3) for x in ext((3,3,3),r,2)))


if __name__ == "__main__":
    check_midpoints()
    check_six()
    check_five()
    check_diamond()
    check_triangle()
