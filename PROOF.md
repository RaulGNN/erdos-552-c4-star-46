# Proof that R(C₄, K₁,₄₆) = 54

This proof is formalised in [`lean/Erdos552N46.lean`](lean/Erdos552N46.lean).

R(C₄, K₁,ₙ) is the least N such that every graph G on N vertices contains a 4-cycle or its complement contains K₁,ₙ.
Subgraphs need not be induced. "C₄-free" means that no two distinct vertices have two common neighbours.

**Translation.** For G on N vertices, the complement contains no K₁,₄₆ exactly when every vertex has at most 45
non-neighbours, that is, when N − 1 − d(v) ≤ 45 for all v, or δ(G) ≥ N − 46.

## Upper bound: R ≤ 54 (Parsons)

Let G be C₄-free on N vertices with δ(G) ≥ 8. Each pair of vertices has at most one common neighbour, so counting paths
of length 2 by their middle vertex gives

  28·N ≤ Σ_v C(d(v), 2) ≤ C(N, 2) = N(N − 1)/2,

hence N ≥ 57. In particular no C₄-free graph on 54 vertices has minimum degree at least 54 − 46 = 8, so R ≤ 54.

## Lower bound: R ≥ 54

We give a C₄-free graph G on 53 vertices with δ(G) = 7 = 53 − 46.

**Vertices.** iⱼ for 0 ≤ i ≤ 16 and j ∈ ℤ/3, and two more vertices P and Q.

**Edges.** For every j ∈ ℤ/3:

- iⱼ ~ k_{j+d} for each entry k^d in row i of the table;
- 15ⱼ ~ 15_{j+1} (a triangle);
- P ~ 7ⱼ, P ~ 16ⱼ, Q ~ 5ⱼ, Q ~ 13ⱼ;

and P ~ Q.

| i | entries k^d |
|---|---|
| 0 | 1^0 1^1 2^1 7^2 8^2 12^0 13^1 |
| 1 | 3^2 6^0 10^1 12^0 13^0 |
| 2 | 8^0 8^1 9^0 11^1 13^1 14^2 |
| 3 | 5^0 6^0 7^1 10^0 11^0 14^0 |
| 4 | 5^2 6^0 6^1 8^0 12^2 15^0 16^0 |
| 5 | 8^2 10^1 12^2 14^2 |
| 6 | 11^1 13^2 16^1 |
| 7 | 11^1 14^0 15^0 16^2 |
| 8 | 12^0 14^2 16^0 |
| 9 | 10^1 10^2 11^0 13^2 15^1 16^2 |
| 10 | 12^0 16^2 |
| 11 | 13^0 14^0 |
| 12 | 15^1 |
| 14 | 15^0 |

The table has 57 entries, so G has 3·57 + 3 + 12 + 1 = 187 edges. The three vertices 8ⱼ have degree 8 and the other 50 have
degree 7. That no two vertices have two common neighbours is a finite check of C(53, 2) = 1378 pairs, done by
`verify/check.py` (three methods) and by `verify/check.c` (two methods, written separately). In the files, iⱼ is vertex
3i + j of `witness/g53_z3.txt`, with P = 51 and Q = 52; `witness/g53.txt` is the same graph with the labels of the search.

So the complement of G has maximum degree 45 and contains no K₁,₄₆. For N < 53, an induced subgraph of G on N vertices is
C₄-free and its complement also contains no K₁,₄₆. Hence R ≥ 54. ∎

## In the notation of Problem #85

Let h(N) be the least m such that every graph on N vertices with minimum degree at least m contains a C₄ (Problem #85
calls it f; Boza uses f for the Ramsey number). The count above shows h(N) ≤ 8 for N ≤ 56, and G shows h(53) > 7.
So **h(53) = 8**. The values h(52) = h(54) = 8 follow from the same count and the known
R(C₄, K₁,₄₅) = 53 (Zhang, Chen and Cheng 2017) and R(C₄, K₁,₄₇) = 55 (Wu, Sun and Radziszowski 2015), so h does not
drop between 52 and 54. This says nothing about the question of Problem #85, which concerns all large N.
