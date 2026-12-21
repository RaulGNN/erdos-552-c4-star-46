"""Independent check of a C4-free witness. Usage: check.py file N s
Three methods: (1) A^2 with exact integers, (2) brute force over all 4-subsets,
(3) distinctness of the neighbour pairs of all vertices."""
import sys, re, itertools as it
import numpy as np
txt = open(sys.argv[1]).read(); N, s = int(sys.argv[2]), int(sys.argv[3])
E = [tuple(map(int, m)) for m in re.findall(r'(\d+)-(\d+)', txt)]
assert all(0 <= a < N and 0 <= b < N and a != b for a, b in E), 'bad vertex or loop'
assert len({frozenset(e) for e in E}) == len(E), 'repeated edge'
assert {v for e in E for v in e} == set(range(N)), 'vertex set is not 0..N-1'
A = np.zeros((N, N), dtype=np.int64)
for a, b in E: A[a, b] = A[b, a] = 1
S = A @ A; deg = np.diag(S).copy(); np.fill_diagonal(S, 0)
m1 = int(S.max()) <= 1
nb = [set(np.flatnonzero(A[v])) for v in range(N)]
bad = 0                                           # a C4 on {a,b,c,d}: three possible cyclic orders
for a, b, c, d in it.combinations(range(N), 4):
    for w, x, y, z in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
        if A[w, x] and A[x, y] and A[y, z] and A[z, w]: bad += 1
pairs = [frozenset(p) for v in range(N) for p in it.combinations(sorted(nb[v]), 2)]
m3 = len(pairs) == len(set(pairs))
print(f"N={N} edges={len(E)} min degree={deg.min()} max degree={deg.max()} degrees={dict(zip(*map(lambda t: t.tolist(), np.unique(deg, return_counts=True))))}")
print("C4-free:", "A^2", m1, "| 4-subsets", bad == 0, "| neighbour pairs", m3)
print("complement max degree", N - 1 - deg.min(), "-> no K_{1,%d} in the complement" % (N - deg.min()))
print("VALID" if m1 and bad == 0 and m3 and deg.min() >= s else "INVALID")
