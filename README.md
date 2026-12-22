# R(C₄, K₁,₄₆) = 54

**Raul Gonzalez-Nicolas**, December 2026. One small value, new to our knowledge, for Erdős Problems
[#552](https://www.erdosproblems.com/552) and [#85](https://www.erdosproblems.com/85).

Archived at Zenodo: [10.5281/zenodo.25507798](https://doi.org/10.5281/zenodo.25507798). Please cite that DOI.

**Theorem.** There is a graph on 53 vertices with minimum degree 7 and no 4-cycle. Hence R(C₄, K₁,₄₆) = 54.

- The graph is explicit: [`witness/g53.txt`](witness/g53.txt) (187 edges, 50 vertices of degree 7, 3 of degree 8).
  A symmetric description that fits in one table is in [`PROOF.md`](PROOF.md).
- The upper bound is a two-line count, also in [`PROOF.md`](PROOF.md). Only the lower bound uses the graph.
- The theorem is formalised in Lean 4 with Mathlib: [`lean/Erdos552N46.lean`](lean/Erdos552N46.lean).

## Check it

```
python3 verify/check.py witness/g53.txt 53 7        # needs numpy; three different C4 tests
gcc -O2 -o check verify/check.c && ./check witness/g53.txt   # separately written C checker
```

`python3 verify/iso.py witness/g53.txt witness/g53_*.txt` computes the automorphism group (order 3) and confirms that
all the files describe the same graph.

## Lean proof

```lean
theorem Erdos552N46.graphRamsey_cycleFour_star46 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 46)) = 54
```

`SimpleGraph.graphRamsey` is copied verbatim from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures), which uses it to state Problem #552. The edge
list in the Lean file is the one in `witness/g53.txt`. Both bounds are proved in the file, without citing Parsons.

```
cd lean && lake exe cache get && lake build      # Lean 4.35.0, Mathlib v4.35.0
```

There is no `sorry` and no `native_decide`: the finite checks run in the Lean kernel (`decide +kernel`), and
`#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. The compiled proof was also accepted by
`leanchecker` and, after export, by the independent type checker `nanoda`.

## What was known

Let r(n) = R(C₄, K₁,ₙ).

- Noviani and Baskoro (2016, Theorem 1.2(i)) prove m+6 ≤ R(C₄, W_m) ≤ m+7 for 46 ≤ m ≤ 51, with W_m on m vertices.
  Since R(C₄, W_{n+1}) = R(C₄, K₁,ₙ) for n ≥ 6 (Zhang, Broersma and Chen,
  [2014](https://doi.org/10.5614/ejgta.2014.2.2.3)), this leaves r(46) ∈ {53, 54}. The upper bound is Parsons' (1975).
- Boza, [arXiv:2409.12770v2](https://arxiv.org/abs/2409.12770) (June 2026): the table gives only the upper bound 54 for n = 46, and
  Remark 12 implies the lower bound 53.
- Known results for n = q² − t with q an odd prime power (Parsons; Zhang, Chen and Cheng 2017), as quoted in
  [arXiv:2506.10477](https://arxiv.org/abs/2506.10477), cover 1 ≤ t ≤ 2⌈q/4⌉ except t = 2⌈q/4⌉ − 1.
  For q = 7 the exception is t = 3, which is n = 46.
- Jain, [Zenodo 10.5281/zenodo.24768979](https://doi.org/10.5281/zenodo.24768979) (December 2026), looked for a
  C₄-free graph with minimum degree 7 on 51 and on 53 vertices, found none, and records both cases as open.

**A sentence in the literature that says otherwise.** arXiv:2506.10477 also states that the value "is known for
2 ≤ n ≤ 50", citing Parsons (1975, 1976) and Zhang, Broersma and Chen (2014). It prints no values. It does not agree with
later sources: Radziszowski's survey [DS1.18](https://doi.org/10.37236/21) (April 2026) still gives 46–47 for n = 39,
[OEIS A006672](https://oeis.org/A006672) stops at n = 38, and Boza (June 2026) leaves n = 42, 44 and 46 undecided. We
therefore believe the sentence is a slip, but we have not been able to read Parsons (1976).

To our knowledge, as of 21 December 2026, the value r(46) had not been published. We read the pages and comment threads of
Problems #85 and #552 on erdosproblems.com, and they do not mention it. We could not access: Parsons, *Graphs from
projective planes*, Aequationes Math. 14 (1976); Chen, Zhang and Zhang, *Star-quadrilateral Ramsey number and beyond*,
Adv. Math. (China) 54 (2025); and the full text of the two 2017 papers of Zhang, Chen and Cheng. Corrections are welcome.

## What this does not show

- It does not solve Problem #552 or Problem #85. Problem #552 asks for R(C₄, K₁,ₙ) in general and we give one value.
  Its $100 question (is r(n) ≤ n + √n − c infinitely often?) and Problem #85 concern infinitely many n, and one value says
  nothing about them.
- It does not decide whether 51 vertices admit such a graph, that is, whether r(44) is 51 or 52.
- We do not claim that the graph is unique. The four successful runs of `sa` that we kept (`witness/g53.txt` and
  `witness/g53_run2.txt` to `g53_run4.txt`) gave the same graph up to isomorphism, as `verify/iso.py` confirms.

## How it was found

`search/sa.c` is a simulated annealer (energy = pairs of vertices weighted by excess common neighbours, plus degree
deficits), started from the Erdős–Rényi polarity graph of order 7 minus 4 random vertices. `search/symsa.c` does the same
among graphs with a prescribed automorphism of prime order. The order 3 symmetry was noticed only after the first graph was found.

```
gcc -O3 -march=native -ffast-math -o sa search/sa.c -lm
./sa 53 7 7 1 209 560 0.30 0.20 1000000000      # seed 209 gave witness/g53.txt on our machine, in 4 s
gcc -O3 -march=native -ffast-math -o symsa search/symsa.c -lm
./symsa 53 7 3 2 11 270 0.9 0.9 300000000
```

The build uses `-march=native -ffast-math`, so another CPU or compiler may follow a different path from the same seed.
In our calibration `sa` with these settings succeeded in 2 of 6 runs of 170 s, and `symsa` in 4 of 4 runs of at most 270 s.

## Use of AI

The search programs, the proof text, the Lean proof and the checks were produced by Claude (Opus 5.6, Anthropic) running in Claude Code,
under the author's direction. A second Claude instance, given no opinion on whether the claim was right, reviewed the
result and the text in two rounds, before the Lean proof was added, and wrote `verify/check.c` from scratch. No human expert has refereed it. The certificate is the edge list, which
anyone can check with a few lines of code.

## Licence

Code: MIT, except the definition of `graphRamsey` in the Lean file, which is from formal-conjectures (Apache 2.0).
Text and data: CC BY 4.0.
