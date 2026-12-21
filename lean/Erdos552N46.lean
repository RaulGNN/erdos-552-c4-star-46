/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
The definition `SimpleGraph.graphRamsey` is copied from google-deepmind/formal-conjectures
(FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean), Copyright 2026 The Formal
Conjectures Authors, Apache License 2.0.
-/
import Mathlib

/-!
# R(C₄, K₁,₄₆) = 54

One value of the Ramsey number in Erdős Problem 552, stated with the definition used for that
problem in google-deepmind/formal-conjectures. The questions of Problem 552 are not addressed.

* Upper bound: a C₄-free graph on 54 vertices has a vertex of degree at most 7 (counting pairs).
* Lower bound: `G53`, an explicit C₄-free graph on 53 vertices with minimum degree 7.
-/

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos552N46

open SimpleGraph Finset

/-! ## Four-cycles and stars -/

/-- A graph contains a 4-cycle iff two distinct vertices have two distinct common neighbours. -/
theorem cycleFour_isContained_iff {V : Type*} (G : SimpleGraph V) :
    (cycleGraph 4).IsContained G ↔
      ∃ a b u v, a ≠ b ∧ u ≠ v ∧ G.Adj a u ∧ G.Adj a v ∧ G.Adj b u ∧ G.Adj b v := by
  constructor
  · rintro ⟨f⟩
    have hf := f.injective
    have h : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := fun i j hij =>
      f.toHom.map_adj hij
    exact ⟨f 0, f 2, f 1, f 3, hf.ne (by decide), hf.ne (by decide), h 0 1 (by decide),
      h 0 3 (by decide), h 2 1 (by decide), h 2 3 (by decide)⟩
  · rintro ⟨a, b, u, v, hab, huv, hau, hav, hbu, hbv⟩
    refine ⟨⟨⟨![a, u, b, v], ?_⟩, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | simp [hau, hav, hbu, hbv, hau.symm, hav.symm, hbu.symm, hbv.symm]
    · intro i j hij
      have := hau.ne; have := hav.ne; have := hbu.ne; have := hbv.ne
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The complement contains `K₁,ₙ` iff some vertex has at least `n` non-neighbours. -/
theorem star_isContained_compl_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ ↔ ∃ v, n ≤ Gᶜ.degree v := by
  rw [completeBipartiteGraph_isContained_iff]
  simp only [Fintype.card_fin, card_eq_one]
  constructor
  · rintro ⟨_, right, ⟨v, rfl⟩, hr, h⟩
    refine ⟨v, ?_⟩
    rw [← hr, ← card_neighborFinset_eq_degree]
    exact card_le_card fun w hw => (mem_neighborFinset _ _ _).mpr (h (by simp) (by simpa using hw))
  · rintro ⟨v, hv⟩
    rw [← card_neighborFinset_eq_degree] at hv
    obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hv
    refine ⟨{v}, s, ⟨v, rfl⟩, hsc, ?_⟩
    intro x hx w hw
    obtain rfl : x = v := by simpa using hx
    exact (mem_neighborFinset _ _ _).mp (hs (by simpa using hw))

/-! ## Upper bound -/

/-- Counting pairs: in a C₄-free graph the 2-subsets of the neighbourhoods are pairwise disjoint. -/
theorem card_mul_choose_two_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : ¬ (cycleGraph 4).IsContained G) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d.choose 2 ≤ (Fintype.card V).choose 2 := by
  rw [cycleFour_isContained_iff] at hG
  have hdisj : ∀ a ∈ (univ : Finset V), ∀ b ∈ (univ : Finset V), a ≠ b →
      Disjoint ((G.neighborFinset a).powersetCard 2) ((G.neighborFinset b).powersetCard 2) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro s hsa hsb
    rw [mem_powersetCard] at hsa hsb
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hsa.2
    have h1 : ∀ x ∈ ({u, v} : Finset V), G.Adj a x := fun x hx =>
      (mem_neighborFinset _ _ _).mp (hsa.1 hx)
    have h2 : ∀ x ∈ ({u, v} : Finset V), G.Adj b x := fun x hx =>
      (mem_neighborFinset _ _ _).mp (hsb.1 hx)
    exact hG ⟨a, b, u, v, hab, huv, h1 u (by simp), h1 v (by simp), h2 u (by simp),
      h2 v (by simp)⟩
  calc Fintype.card V * d.choose 2
      = ∑ _v : V, d.choose 2 := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ ∑ v : V, (G.degree v).choose 2 := sum_le_sum fun v _ => Nat.choose_le_choose 2 (hd v)
    _ = ∑ v : V, ((G.neighborFinset v).powersetCard 2).card := by
        simp only [card_powersetCard, card_neighborFinset_eq_degree]
    _ = (univ.biUnion fun v => (G.neighborFinset v).powersetCard 2).card :=
        (card_biUnion hdisj).symm
    _ ≤ ((univ : Finset V).powersetCard 2).card := card_le_card fun s hs => by
        obtain ⟨v, _, hv⟩ := mem_biUnion.mp hs
        exact powersetCard_mono (subset_univ _) hv
    _ = (Fintype.card V).choose 2 := by rw [card_powersetCard, card_univ]

/-- A C₄-free graph on 54 vertices has a vertex of degree at most 7. -/
theorem exists_degree_le_seven (G : SimpleGraph (Fin 54)) [DecidableRel G.Adj]
    (hG : ¬ (cycleGraph 4).IsContained G) : ∃ v, G.degree v ≤ 7 := by
  by_contra! hd
  have h := card_mul_choose_two_le G hG (d := 8) hd
  rw [Fintype.card_fin, Nat.choose_two_right, Nat.choose_two_right] at h
  omega

/-! ## Lower bound: the graph on 53 vertices -/

/-- The edge list of `witness/g53.txt`: 187 edges on the vertices `0, …, 52`. -/
def edges : List (ℕ × ℕ) := [
  (0, 1), (3, 6), (1, 7), (3, 7), (5, 7), (2, 9), (5, 9), (2, 10), (3, 12), (8, 14), (9, 14),
  (8, 15), (12, 15), (3, 16), (13, 16), (3, 17), (10, 17), (11, 17), (0, 18), (1, 18), (9, 18),
  (16, 18), (7, 19), (11, 19), (1, 20), (17, 20), (16, 21), (20, 21), (1, 22), (4, 22), (6, 22),
  (10, 22), (13, 22), (0, 23), (21, 23), (5, 24), (6, 24), (3, 25), (8, 25), (17, 25), (23, 25),
  (0, 26), (3, 26), (14, 26), (4, 27), (12, 27), (4, 28), (9, 28), (18, 28), (19, 28), (25, 28),
  (1, 29), (8, 29), (11, 29), (6, 30), (11, 30), (18, 30), (0, 31), (2, 31), (11, 31), (13, 31),
  (26, 31), (2, 32), (23, 32), (25, 32), (30, 32), (5, 33), (8, 33), (13, 33), (24, 33),
  (25, 33), (2, 34), (4, 34), (7, 34), (8, 34), (21, 34), (27, 34), (31, 34), (19, 35),
  (21, 35), (33, 35), (0, 36), (4, 36), (15, 36), (17, 36), (35, 36), (14, 37), (19, 37),
  (22, 37), (26, 37), (32, 37), (35, 37), (10, 38), (21, 38), (24, 38), (26, 38), (28, 38),
  (29, 38), (7, 39), (10, 39), (14, 39), (23, 39), (1, 40), (2, 40), (12, 40), (20, 40),
  (24, 40), (32, 40), (5, 41), (9, 41), (11, 41), (12, 41), (15, 41), (21, 41), (22, 41),
  (9, 42), (13, 42), (14, 42), (17, 42), (20, 42), (27, 42), (6, 43), (15, 43), (20, 43),
  (28, 43), (31, 43), (39, 43), (2, 44), (6, 44), (9, 44), (29, 44), (35, 44), (36, 44),
  (10, 45), (12, 45), (18, 45), (27, 45), (30, 45), (33, 45), (35, 45), (8, 46), (10, 46),
  (15, 46), (16, 46), (19, 46), (12, 47), (13, 47), (23, 47), (29, 47), (39, 47), (44, 47),
  (7, 48), (13, 48), (15, 48), (30, 48), (32, 48), (36, 48), (38, 48), (4, 49), (11, 49),
  (14, 49), (16, 49), (24, 49), (39, 49), (40, 49), (4, 50), (5, 50), (20, 50), (26, 50),
  (30, 50), (46, 50), (47, 50), (5, 51), (16, 51), (27, 51), (29, 51), (32, 51), (37, 51),
  (43, 51), (0, 52), (6, 52), (19, 52), (23, 52), (24, 52), (27, 52), (42, 52), (46, 52)]

/-- Bit `v` of the `u`-th number is set iff `u` and `v` are adjacent. -/
def masks : List ℕ := [
  4503670570090498, 1100054003841, 18715319993856, 100864192, 1688936166457344,
  3379907350495872, 4529989001150472, 282041912918058, 70395084455936, 24189524525092,
  106377754312708, 565152735428608, 179220529577992, 426621253255168, 568035261809408,
  362907556647168, 2885118513651720, 4466800593928, 35185714332163, 4574140438677632,
  1140193560231938, 2525450272768, 2336462218322, 4644891202158593, 5067932560261216,
  13161857288, 1126314371203081, 6794999039528976, 9071005270544, 2410404365994242,
  1442563550873664, 8813340010501, 2534512856662020, 35218782167328, 2283798932, 52991309119488,
  299101522657297, 2251838540234752, 281475868001280, 712483543204992, 562954266218502, 6330912,
  4503599762792960, 2252351986499648, 140841104441924, 44157899776, 5629499534836992,
  1144042393972736, 348966133888, 1649284302864, 211107374432304, 8938498097184, 74766950596673]

/-- The neighbours of `u`, as a bit mask. -/
def mask (u : Fin 53) : ℕ := masks.getD u 0

/-- The masks and the edge list describe the same relation. -/
theorem mask_eq_edges : ∀ u v : Fin 53,
    (mask u).testBit v = (edges.contains (u.val, v.val) || edges.contains (v.val, u.val)) := by
  decide +kernel

/-- The graph with edge list `edges`. -/
def G53 : SimpleGraph (Fin 53) where
  Adj u v := (u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide +kernel⟩

theorem G53_adj_iff (u v : Fin 53) : G53.Adj u v ↔ (mask u).testBit v = true := by
  rw [mask_eq_edges]; simp [G53]

instance : DecidableRel G53.Adj := fun u v => decidable_of_iff _ (G53_adj_iff u v).symm

/-- The common neighbours of two distinct vertices form a mask with at most one bit. -/
theorem mask_inter : ∀ u v : Fin 53, u ≠ v →
    mask u &&& mask v = 0 ∨ mask u &&& mask v = 2 ^ (mask u &&& mask v).log2 := by
  decide +kernel

theorem G53_free : ¬ (cycleGraph 4).IsContained G53 := by
  rw [cycleFour_isContained_iff]
  rintro ⟨a, b, u, v, hab, huv, hau, hav, hbu, hbv⟩
  rw [G53_adj_iff] at hau hav hbu hbv
  have hu : (mask a &&& mask b).testBit u = true := by simp [Nat.testBit_and, hau, hbu]
  have hv : (mask a &&& mask b).testBit v = true := by simp [Nat.testBit_and, hav, hbv]
  rcases mask_inter a b hab with h | h
  · simp [h] at hu
  · rw [h, Nat.testBit_two_pow] at hu hv
    simp only [decide_eq_true_eq] at hu hv
    exact huv (Fin.ext (hu.symm.trans hv))

theorem G53_compl_degree : ∀ v, G53ᶜ.degree v ≤ 45 := by
  decide +kernel

/-- `G53` has minimum degree 7. -/
theorem G53_minDegree : G53.minDegree = 7 := by
  refine le_antisymm ?_ (G53.le_minDegree_of_forall_le_degree 7 (by decide +kernel))
  have h : G53.degree 0 = 7 := by decide +kernel
  exact h ▸ G53.minDegree_le_degree 0

theorem G53_compl_free :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 46)).IsContained G53ᶜ := by
  rw [star_isContained_compl_iff]
  rintro ⟨v, hv⟩
  have := G53_compl_degree v
  omega

/-! ## The value -/

/-- **R(C₄, K₁,₄₆) = 54.** -/
theorem graphRamsey_cycleFour_star46 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 46)) = 54 := by
  classical
  have hmem : (54 : ℕ) ∈ { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
      (cycleGraph 4).IsContained C ∨
        (completeBipartiteGraph (Fin 1) (Fin 46)).IsContained Cᶜ } := by
    intro C
    by_cases hC : (cycleGraph 4).IsContained C
    · exact Or.inl hC
    · right
      obtain ⟨v, hv⟩ := exists_degree_le_seven C hC
      rw [star_isContained_compl_iff]
      refine ⟨v, ?_⟩
      rw [degree_compl, Fintype.card_fin]
      omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨54, hmem⟩ fun n hn => ?_)
  by_contra! hlt
  have hle : n ≤ 53 := by omega
  let e : Fin n ↪ Fin 53 := Fin.castLEEmb hle
  rcases hn (G53.comap e) with h | h
  · exact G53_free (h.trans ⟨(Embedding.comap e G53).toCopy⟩)
  · refine G53_compl_free (h.trans ⟨⟨⟨e, ?_⟩, e.injective⟩⟩)
    intro a b hab
    rw [compl_adj] at hab ⊢
    exact ⟨e.injective.ne hab.1, hab.2⟩

end Erdos552N46
