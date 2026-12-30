module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Pillar 3: Exact 3-Line Venn-Diagram Quadratic Energy Identity & Trace Edge-Subadditivity Bounds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Section 5 (Lemma 5.1, Lemma 5.2 Case II
tight-cluster equivalence relation, and Lemma 5.3 trace edge-subadditivity and component
edge-disjointness):

1. `venn_double_edge_count_exact`: exact double-edge count
   `2 * |⋃ pairEdges (D i)| = ∑_S n_S * ((∑_{T : S ∩ T ≠ ∅} n_T) - 1)` for any `m`-tuple of
   finite sets `D : Fin m → Finset V`.
2. `venn_quadratic_energy_identity`: exact anchor-rule quadratic energy identity (Lemma 5.1)
   `2 * E = (k - 1) * N + ∑_S n_S * ∑_{T : anc S ∉ T ∧ S ∩ T ≠ ∅} n_T`.
3. `venn_quadratic_energy_pair_bound`: exact eq. (35) inequality
   `N - 2 E / (k - 1) ≤ - |D_i ∩ D_j| * (k - |D_i ∩ D_j|) / (k - 1)` for every pair `i, j : Fin m`.
4. `tight_cluster_equiv_relation`: exact Lemma 5.2 Case II equivalence relation showing
   `i ≡ j ↔ |D_i ∩ D_j| > k - M` is reflexive, symmetric, and transitive whenever `k > 3 M` and
   every pair has `|D_i ∩ D_j| < M` or `|D_i ∩ D_j| > k - M`.
5. `component_edge_disjointness`: if every `A ∈ C₁` and `B ∈ C₂` satisfy `|A ∩ B| ≤ 1`, then the
   edge unions `C₁.biUnion pairEdges` and `C₂.biUnion pairEdges` are disjoint (Lemma 5.3 step 3).
6. `trace_edge_subadditivity_bound`: exact eq. (39) subadditivity
   `|U_all| ≤ |U_S| + (r - |S|) * (C(k, 2) - 1)` and `q^{(C(k,2)-1)(r-|S|)} q^{|U_S|} ≤ q^{|U_all|}`.
-/

@[expose] public section

namespace ChifExact

open Finset
open scoped Classical

/-! ### Core Pair-Edge and Venn-Diagram Definitions -/

/-- All unordered distinct pairs `{u, v}` with `u, v ∈ A` as a `Finset (Sym2 V)`. -/
def pairEdges {V : Type*} [DecidableEq V] (A : Finset V) : Finset (Sym2 V) :=
  A.offDiag.image (fun p => s(p.1, p.2))

/-- Vertex union `⋃_{i} D i` of an `m`-tuple of finite sets. -/
def unionVerts {V : Type*} [DecidableEq V] {m : ℕ} (D : Fin m → Finset V) : Finset V :=
  Finset.univ.biUnion D

/-- Edge union `⋃_{i} pairEdges (D i)` of an `m`-tuple of finite sets. -/
def unionEdges {V : Type*} [DecidableEq V] {m : ℕ} (D : Fin m → Finset V) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i => pairEdges (D i))

/-- All nonempty index subsets `S ⊆ Fin m`. -/
def nonemptySubsets (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter Finset.Nonempty

/-- Venn region of vertices belonging to `D i` iff `i ∈ S`. -/
noncomputable def vennRegion {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) (S : Finset (Fin m)) : Finset V :=
  (unionVerts D).filter (fun v => ∀ i : Fin m, i ∈ S ↔ v ∈ D i)

/-! ### Helper Lemmas on `pairEdges` and Venn Partitions -/

lemma mem_pairEdges_iff {V : Type*} [DecidableEq V] {A : Finset V} {e : Sym2 V} :
    e ∈ pairEdges A ↔ ∃ u v : V, u ∈ A ∧ v ∈ A ∧ u ≠ v ∧ s(u, v) = e := by
  unfold pairEdges
  simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨hu, hv, hne⟩, rfl⟩
    exact ⟨u, v, hu, hv, hne, rfl⟩
  · rintro ⟨u, v, hu, hv, hne, rfl⟩
    exact ⟨u, v, ⟨hu, hv, hne⟩, rfl⟩

lemma card_pairEdges {V : Type*} [DecidableEq V] (A : Finset V) :
    (pairEdges A).card = A.card.choose 2 := by
  have hdouble : 2 * (pairEdges A).card = A.offDiag.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := A.offDiag) (t := pairEdges A)
      (f := fun p : V × V => s(p.1, p.2)) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [hfib]
    have h2 : ∑ e ∈ pairEdges A, (A.offDiag.filter (fun p => s(p.1, p.2) = e)).card
        = ∑ _e ∈ pairEdges A, 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rcases mem_pairEdges_iff.mp he with ⟨a, b, ha, hb, hab, rfl⟩
      have hset : A.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Prod.mk.injEq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.offDiag_card] at hdouble
  have hchoose := Nat.choose_two_right A.card
  have h2choose : 2 * A.card.choose 2 = A.card * A.card - A.card := by
    rw [hchoose]
    have heven : 2 ∣ A.card * (A.card - 1) := Nat.even_mul_pred_self A.card |>.two_dvd
    have hmul := Nat.mul_div_cancel' heven
    rw [hmul, Nat.mul_sub_left_distrib, mul_one]
  omega

lemma vennRegion_pairwiseDisjoint {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) (ℱ : Finset (Finset (Fin m))) :
    (ℱ : Set (Finset (Fin m))).PairwiseDisjoint (vennRegion D) := by
  intro S _ T _ hST
  refine Finset.disjoint_left.mpr fun v hvS hvT => hST ?_
  have hS := (Finset.mem_filter.mp hvS).2
  have hT := (Finset.mem_filter.mp hvT).2
  ext i
  exact (hS i).trans (hT i).symm

lemma biUnion_vennRegion_eq_unionVerts {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) :
    (nonemptySubsets m).biUnion (vennRegion D) = unionVerts D := by
  ext v
  simp only [Finset.mem_biUnion, nonemptySubsets, Finset.mem_filter, Finset.mem_univ, true_and,
    vennRegion]
  constructor
  · rintro ⟨_, _, hv, _⟩; exact hv
  · intro hv
    let S : Finset (Fin m) := Finset.univ.filter (fun i => v ∈ D i)
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    refine ⟨S, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩, hv, ?_⟩
    intro j
    simp [S]

lemma sum_vennRegion_card_unionVerts {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) :
    ∑ S ∈ nonemptySubsets m, (vennRegion D S).card = (unionVerts D).card := by
  rw [← Finset.card_biUnion (vennRegion_pairwiseDisjoint D (nonemptySubsets m)),
    biUnion_vennRegion_eq_unionVerts]

lemma sum_vennRegion_card_mem {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) (i : Fin m) :
    ∑ S ∈ (nonemptySubsets m).filter (fun S => i ∈ S), (vennRegion D S).card = (D i).card := by
  rw [← Finset.card_biUnion (vennRegion_pairwiseDisjoint D _)]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, nonemptySubsets, Finset.mem_univ, true_and,
    vennRegion]
  constructor
  · rintro ⟨S, ⟨_, hiS⟩, _, hmem⟩
    exact (hmem i).mp hiS
  · intro hvi
    let S : Finset (Fin m) := Finset.univ.filter (fun j => v ∈ D j)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
    have hvU : v ∈ unionVerts D := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
    exact ⟨S, ⟨⟨i, hiS⟩, hiS⟩, hvU, fun j => by simp [S]⟩

lemma sum_vennRegion_card_inter {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) (i j : Fin m) :
    ∑ S ∈ (nonemptySubsets m).filter (fun S => i ∈ S ∧ j ∈ S), (vennRegion D S).card
      = (D i ∩ D j).card := by
  rw [← Finset.card_biUnion (vennRegion_pairwiseDisjoint D _)]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, nonemptySubsets, Finset.mem_univ, true_and,
    vennRegion, Finset.mem_inter]
  constructor
  · rintro ⟨S, ⟨_, hiS, hjS⟩, _, hmem⟩
    exact ⟨(hmem i).mp hiS, (hmem j).mp hjS⟩
  · rintro ⟨hvi, hvj⟩
    let S : Finset (Fin m) := Finset.univ.filter (fun r => v ∈ D r)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
    have hvU : v ∈ unionVerts D := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
    exact ⟨S, ⟨⟨i, hiS⟩, hiS, hjS⟩, hvU, fun r => by simp [S]⟩

lemma sum_vennRegion_card_sdiff {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) (i j : Fin m) :
    ∑ T ∈ (nonemptySubsets m).filter (fun T => i ∉ T ∧ j ∈ T), (vennRegion D T).card
      = (D j \ D i).card := by
  rw [← Finset.card_biUnion (vennRegion_pairwiseDisjoint D _)]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, nonemptySubsets, Finset.mem_univ, true_and,
    vennRegion, Finset.mem_sdiff]
  constructor
  · rintro ⟨T, ⟨_, hiT, hjT⟩, _, hmem⟩
    exact ⟨(hmem j).mp hjT, fun hvi => hiT ((hmem i).mpr hvi)⟩
  · rintro ⟨hvj, hvi⟩
    let T : Finset (Fin m) := Finset.univ.filter (fun r => v ∈ D r)
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
    have hiT : i ∉ T := fun h => hvi (Finset.mem_filter.mp h).2
    have hvU : v ∈ unionVerts D := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hvj⟩
    exact ⟨T, ⟨⟨j, hjT⟩, hiT, hjT⟩, hvU, fun r => by simp [T]⟩

/-! ### Theorem 1: Exact Venn Double-Edge Count Identity -/

theorem venn_double_edge_count_exact {V : Type*} [DecidableEq V] {m : ℕ}
    (D : Fin m → Finset V) :
    2 * (unionEdges D).card
      = ∑ S ∈ nonemptySubsets m,
          (vennRegion D S).card
            * ((∑ T ∈ (nonemptySubsets m).filter (fun T => (S ∩ T).Nonempty),
                  (vennRegion D T).card) - 1) := by
  let adjPairs : Finset (V × V) :=
    (unionVerts D).offDiag.filter (fun p => ∃ i : Fin m, p.1 ∈ D i ∧ p.2 ∈ D i)
  have h1 : 2 * (unionEdges D).card = adjPairs.card := by
    have hmap : ∀ p ∈ adjPairs, s(p.1, p.2) ∈ unionEdges D := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_off, ⟨i, h1, h2⟩⟩
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp_off).2.2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        mem_pairEdges_iff.mpr ⟨p.1, p.2, h1, h2, hne, rfl⟩⟩
    have hfib := Finset.card_eq_sum_card_fiberwise (s := adjPairs) (t := unionEdges D)
      (f := fun p : V × V => s(p.1, p.2)) hmap
    rw [hfib]
    have h2 : ∑ e ∈ unionEdges D, (adjPairs.filter (fun p => s(p.1, p.2) = e)).card
        = ∑ _e ∈ unionEdges D, 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
      rcases mem_pairEdges_iff.mp hei with ⟨a, b, ha, hb, hab, rfl⟩
      have haU : a ∈ unionVerts D := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
      have hbU : b ∈ unionVerts D := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb⟩
      have hset : adjPairs.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [adjPairs, Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff,
          Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨haU, hbU, hab⟩, ⟨i, ha, hb⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hbU, haU, hab.symm⟩, ⟨i, hb, ha⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : adjPairs.card = ∑ u ∈ unionVerts D,
      ((unionVerts D).filter (fun v => v ≠ u ∧ ∃ i : Fin m, u ∈ D i ∧ v ∈ D i)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := adjPairs) (t := unionVerts D)
      (f := Prod.fst) (fun p hp => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1)
    rw [hfib]
    refine Finset.sum_congr rfl fun u hu => ?_
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_adj, rfl⟩
      rcases Finset.mem_filter.mp hp_adj with ⟨hp_off, hex⟩
      rcases Finset.mem_offDiag.mp hp_off with ⟨_, hv, hne⟩
      exact Finset.mem_filter.mpr ⟨hv, hne.symm, hex⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvU, hvu, hex⟩
      refine ⟨(u, v), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hu, hvU, hvu.symm⟩, hex⟩
  rw [h1, h2]
  have houter :
      ∑ u ∈ unionVerts D,
          ((unionVerts D).filter (fun v => v ≠ u ∧ ∃ i : Fin m, u ∈ D i ∧ v ∈ D i)).card
        = ∑ S ∈ nonemptySubsets m, ∑ u ∈ vennRegion D S,
            ((unionVerts D).filter (fun v => v ≠ u ∧ ∃ i : Fin m, u ∈ D i ∧ v ∈ D i)).card := by
    have hdisj := vennRegion_pairwiseDisjoint D (nonemptySubsets m)
    rw [← Finset.sum_biUnion hdisj, biUnion_vennRegion_eq_unionVerts D]
  rw [houter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hconst : ∀ u ∈ vennRegion D S,
      ((unionVerts D).filter (fun v => v ≠ u ∧ ∃ i : Fin m, u ∈ D i ∧ v ∈ D i)).card
        = (∑ T ∈ (nonemptySubsets m).filter (fun T => (S ∩ T).Nonempty),
            (vennRegion D T).card) - 1 := by
    intro u hu
    have hu_mem := (Finset.mem_filter.mp hu).2
    let nbrs : Finset V :=
      ((nonemptySubsets m).filter (fun T => (S ∩ T).Nonempty)).biUnion (vennRegion D)
    have hnbrs_eq :
        (unionVerts D).filter (fun v => v ≠ u ∧ ∃ i : Fin m, u ∈ D i ∧ v ∈ D i)
          = nbrs.erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, nbrs, Finset.mem_biUnion, nonemptySubsets,
        Finset.mem_univ, true_and, vennRegion]
      constructor
      · rintro ⟨hvU, hvu, i, hui, hvi⟩
        refine ⟨hvu, ?_⟩
        let T : Finset (Fin m) := Finset.univ.filter (fun j => v ∈ D j)
        have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
        have hiS : i ∈ S := (hu_mem i).mpr hui
        exact ⟨T, ⟨⟨i, hiT⟩, ⟨i, Finset.mem_inter.mpr ⟨hiS, hiT⟩⟩⟩, hvU, fun j => by simp [T]⟩
      · rintro ⟨hvu, T, ⟨_, ⟨i, hiST⟩⟩, hvU, hv_mem⟩
        rcases Finset.mem_inter.mp hiST with ⟨hiS, hiT⟩
        exact ⟨hvU, hvu, i, (hu_mem i).mp hiS, (hv_mem i).mp hiT⟩
    have hu_in_nbrs : u ∈ nbrs := by
      refine Finset.mem_biUnion.mpr ⟨S, ?_, hu⟩
      refine Finset.mem_filter.mpr ⟨hS, ?_⟩
      simpa using hS_ne
    rw [hnbrs_eq, Finset.card_erase_of_mem hu_in_nbrs]
    rw [Finset.card_biUnion (vennRegion_pairwiseDisjoint D _)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-! ### Theorem 2: Exact Anchor-Rule Venn Quadratic Energy Identity (Lemma 5.1) -/

theorem venn_quadratic_energy_identity {V : Type*} [DecidableEq V] {m k : ℕ}
    (hk : 1 ≤ k) (D : Fin m → Finset V) (hcard : ∀ i : Fin m, (D i).card = k)
    (anc : Finset (Fin m) → Fin m) (hanc : ∀ S : Finset (Fin m), S.Nonempty → anc S ∈ S) :
    2 * (unionEdges D).card
      = (k - 1) * (unionVerts D).card
        + ∑ S ∈ nonemptySubsets m,
            (vennRegion D S).card
              * ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                  (vennRegion D T).card := by
  rw [venn_double_edge_count_exact D]
  have hinner : ∀ S ∈ nonemptySubsets m,
      ((∑ T ∈ (nonemptySubsets m).filter (fun T => (S ∩ T).Nonempty),
          (vennRegion D T).card) - 1)
        = (k - 1)
          + ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
              (vennRegion D T).card := by
    intro S hS
    have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hancS : anc S ∈ S := hanc S hS_ne
    let A := (nonemptySubsets m).filter (fun T => anc S ∈ T)
    let B := (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty)
    have hunion : (nonemptySubsets m).filter (fun T => (S ∩ T).Nonempty) = A ∪ B := by
      ext T
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hT, hST⟩
        by_cases ha : anc S ∈ T
        · exact Or.inl ⟨hT, ha⟩
        · exact Or.inr ⟨hT, ha, hST⟩
      · rintro (⟨hT, ha⟩ | ⟨hT, _, hST⟩)
        · exact ⟨hT, ⟨anc S, Finset.mem_inter.mpr ⟨hancS, ha⟩⟩⟩
        · exact ⟨hT, hST⟩
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun T hTA hTB => ?_
      exact (Finset.mem_filter.mp hTB).2.1 (Finset.mem_filter.mp hTA).2
    have hsumA : ∑ T ∈ A, (vennRegion D T).card = k := by
      rw [sum_vennRegion_card_mem D (anc S), hcard (anc S)]
    rw [hunion, Finset.sum_union hdisj, hsumA]
    dsimp only [B]
    omega
  calc
    ∑ S ∈ nonemptySubsets m,
        (vennRegion D S).card
          * ((∑ T ∈ (nonemptySubsets m).filter (fun T => (S ∩ T).Nonempty),
                (vennRegion D T).card) - 1)
        = ∑ S ∈ nonemptySubsets m,
            ((vennRegion D S).card * (k - 1)
              + (vennRegion D S).card
                * ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                    (vennRegion D T).card) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hinner S hS, mul_add]
    _ = (∑ S ∈ nonemptySubsets m, (vennRegion D S).card * (k - 1))
          + ∑ S ∈ nonemptySubsets m,
              (vennRegion D S).card
                * ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                    (vennRegion D T).card := Finset.sum_add_distrib
    _ = (k - 1) * (unionVerts D).card
          + ∑ S ∈ nonemptySubsets m,
              (vennRegion D S).card
                * ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                    (vennRegion D T).card := by
          rw [← Finset.sum_mul, sum_vennRegion_card_unionVerts D, mul_comm]

/-! ### Theorem 3: Exact Venn Quadratic Energy Pair Bound (Lemma 5.1, eq. (35)) -/

theorem venn_quadratic_energy_pair_bound {V : Type*} [DecidableEq V] {m k : ℕ}
    (hk : 2 ≤ k) (D : Fin m → Finset V) (hcard : ∀ i : Fin m, (D i).card = k)
    (i j : Fin m) :
    ((unionVerts D).card : ℝ) - 2 * ((unionEdges D).card : ℝ) / ((k : ℝ) - 1)
      ≤ -(((D i ∩ D j).card : ℝ) * ((k : ℝ) - ((D i ∩ D j).card : ℝ))) / ((k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let anc : Finset (Fin m) → Fin m := fun S =>
    if h : i ∈ S ∧ j ∈ S then i else if hne : S.Nonempty then S.min' hne else i
  have hanc : ∀ S : Finset (Fin m), S.Nonempty → anc S ∈ S := by
    intro S hne
    dsimp only [anc]
    split_ifs with h
    · exact h.1
    · exact Finset.min'_mem S hne
  have hid := venn_quadratic_energy_identity (by omega : 1 ≤ k) D hcard anc hanc
  have hnat_bound :
      (k - 1) * (unionVerts D).card + (D i ∩ D j).card * (k - (D i ∩ D j).card)
        ≤ 2 * (unionEdges D).card := by
    rw [hid]
    refine Nat.add_le_add_left ?_ _
    by_cases hij : i = j
    · subst hij
      rw [Finset.inter_self, hcard i, Nat.sub_self, mul_zero]
      exact Nat.zero_le _
    · have hsub_S :
          (nonemptySubsets m).filter (fun S => i ∈ S ∧ j ∈ S) ⊆ nonemptySubsets m :=
        Finset.filter_subset _ _
      have hterm_ge :
          ∀ S ∈ (nonemptySubsets m).filter (fun S => i ∈ S ∧ j ∈ S),
            (D j \ D i).card
              ≤ ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                  (vennRegion D T).card := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨_, hiS, hjS⟩
        have hanc_eq : anc S = i := by
          dsimp only [anc]
          simp [hiS, hjS]
        rw [hanc_eq, ← sum_vennRegion_card_sdiff D i j]
        refine Finset.sum_le_sum_of_subset ?_
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hT_ne, hiT, hjT⟩
        exact Finset.mem_filter.mpr ⟨hT_ne, hiT, ⟨j, Finset.mem_inter.mpr ⟨hjS, hjT⟩⟩⟩
      have hprod :
          (D i ∩ D j).card * (D j \ D i).card
            ≤ ∑ S ∈ (nonemptySubsets m).filter (fun S => i ∈ S ∧ j ∈ S),
                (vennRegion D S).card
                  * ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                      (vennRegion D T).card := by
        calc
          (D i ∩ D j).card * (D j \ D i).card
              = (∑ S ∈ (nonemptySubsets m).filter (fun S => i ∈ S ∧ j ∈ S),
                  (vennRegion D S).card) * (D j \ D i).card := by
                rw [sum_vennRegion_card_inter D i j]
          _ = ∑ S ∈ (nonemptySubsets m).filter (fun S => i ∈ S ∧ j ∈ S),
                (vennRegion D S).card * (D j \ D i).card := Finset.sum_mul _ _ _
          _ ≤ ∑ S ∈ (nonemptySubsets m).filter (fun S => i ∈ S ∧ j ∈ S),
                (vennRegion D S).card
                  * ∑ T ∈ (nonemptySubsets m).filter (fun T => anc S ∉ T ∧ (S ∩ T).Nonempty),
                      (vennRegion D T).card :=
                Finset.sum_le_sum fun S hS => Nat.mul_le_mul_left _ (hterm_ge S hS)
      have hsdiff_card : (D j \ D i).card = k - (D i ∩ D j).card := by
        have h1 := Finset.card_sdiff_add_card_inter (D j) (D i)
        rw [hcard j, Finset.inter_comm] at h1
        omega
      rw [hsdiff_card] at hprod
      exact hprod.trans (Finset.sum_le_sum_of_subset hsub_S)
  have hreal :
      ((k : ℝ) - 1) * ((unionVerts D).card : ℝ)
        + ((D i ∩ D j).card : ℝ) * ((k : ℝ) - ((D i ∩ D j).card : ℝ))
        ≤ 2 * ((unionEdges D).card : ℝ) := by
    have hle_k : (D i ∩ D j).card ≤ k := by
      rw [← hcard i]
      exact Finset.card_le_card Finset.inter_subset_left
    have hcast :
        (((k - 1) * (unionVerts D).card + (D i ∩ D j).card * (k - (D i ∩ D j).card) : ℕ) : ℝ)
          ≤ ((2 * (unionEdges D).card : ℕ) : ℝ) := by exact_mod_cast hnat_bound
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hle_k] at hcast
    exact hcast
  have hdiv :
      (((k : ℝ) - 1) * ((unionVerts D).card : ℝ)
        + ((D i ∩ D j).card : ℝ) * ((k : ℝ) - ((D i ∩ D j).card : ℝ))) / ((k : ℝ) - 1)
        ≤ (2 * ((unionEdges D).card : ℝ)) / ((k : ℝ) - 1) :=
    div_le_div_of_nonneg_right hreal hk_pos.le
  have hne : ((k : ℝ) - 1) ≠ 0 := hk_pos.ne'
  rw [add_div, mul_div_cancel_left₀ _ hne] at hdiv
  rw [neg_div]
  linarith

/-! ### Theorem 4: Tight-Cluster Equivalence Relation (Lemma 5.2 Case II) -/

theorem tight_cluster_equiv_relation {V : Type*} [DecidableEq V] {m k M : ℕ}
    (D : Fin m → Finset V) (hcard : ∀ i : Fin m, (D i).card = k)
    (hkM : 3 * M < k)
    (hdich : ∀ i j : Fin m, (D i ∩ D j).card < M ∨ k - M < (D i ∩ D j).card) :
    Equivalence (fun i j : Fin m => k - M < (D i ∩ D j).card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Finset.inter_self, hcard i]
    by_cases hM : M = 0
    · subst hM
      have := hdich i i
      rw [Finset.inter_self, hcard i] at this
      omega
    · omega
  · intro i j hij
    rwa [Finset.inter_comm]
  · intro i j l hij hjl
    have hunion : ((D i ∩ D j) ∪ (D j ∩ D l)).card ≤ k := by
      rw [← hcard j]
      refine Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left)
    have hinc := Finset.card_union_add_card_inter (D i ∩ D j) (D j ∩ D l)
    have hinter_sub : (D i ∩ D j) ∩ (D j ∩ D l) ⊆ D i ∩ D l := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv2).2⟩
    have hinter_le : ((D i ∩ D j) ∩ (D j ∩ D l)).card ≤ (D i ∩ D l).card :=
      Finset.card_le_card hinter_sub
    have hge : M ≤ (D i ∩ D l).card := by omega
    rcases hdich i l with hlt | hgt
    · omega
    · exact hgt

/-! ### Theorem 5: Component Edge Disjointness Under `|A ∩ B| ≤ 1` (Lemma 5.3) -/

theorem component_edge_disjointness {V : Type*} [DecidableEq V]
    (C₁ C₂ : Finset (Finset V))
    (hovlp : ∀ A ∈ C₁, ∀ B ∈ C₂, (A ∩ B).card ≤ 1) :
    Disjoint (C₁.biUnion pairEdges) (C₂.biUnion pairEdges) := by
  refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
  obtain ⟨A, hA, heA⟩ := Finset.mem_biUnion.mp he₁
  obtain ⟨B, hB, heB⟩ := Finset.mem_biUnion.mp he₂
  rcases mem_pairEdges_iff.mp heA with ⟨u, v, huA, hvA, huv, rfl⟩
  rcases mem_pairEdges_iff.mp heB with ⟨x, y, hxB, hyB, _, hxy⟩
  have huvB : u ∈ B ∧ v ∈ B := by
    rw [Sym2.eq, Sym2.rel_iff'] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hxB, hyB⟩
    · exact ⟨hyB, hxB⟩
  have hsub : ({u, v} : Finset V) ⊆ A ∩ B := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Finset.mem_inter.mpr ⟨huA, huvB.1⟩
    · rw [Finset.mem_singleton.mp hw']
      exact Finset.mem_inter.mpr ⟨hvA, huvB.2⟩
  have h2 : 2 ≤ (A ∩ B).card := by
    rw [← Finset.card_pair huv]
    exact Finset.card_le_card hsub
  have h1 := hovlp A hA B hB
  omega

/-! ### Theorem 6: Trace Edge-Subadditivity Bound (Lemma 5.3, eq. (39)) -/

theorem trace_edge_subadditivity_bound {V : Type*} [DecidableEq V] {r k : ℕ}
    (B : Fin r → Finset V) (e : Fin r → Sym2 V)
    (hcard : ∀ i : Fin r, (B i).card = k)
    (he : ∀ i : Fin r, e i ∈ pairEdges (B i))
    (S : Finset (Fin r)) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let U_S : Finset (Sym2 V) := S.biUnion (fun i => pairEdges (B i)) ∪ Finset.univ.image e
    (unionEdges B).card ≤ U_S.card + (r - S.card) * (k.choose 2 - 1)
      ∧ (q ^ (k.choose 2 - 1)) ^ (r - S.card) * q ^ U_S.card ≤ q ^ (unionEdges B).card := by
  intro U_S
  have hsub :
      unionEdges B ⊆ U_S ∪ (Finset.univ \ S).biUnion (fun i => (pairEdges (B i)).erase (e i)) := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    by_cases hiS : i ∈ S
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiS, hxi⟩))
    · by_cases hxe : x = e i
      · subst hxe
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩)
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
        · exact Finset.mem_erase.mpr ⟨hxe, hxi⟩
  have hcard_le : (unionEdges B).card ≤ U_S.card + (r - S.card) * (k.choose 2 - 1) := by
    calc
      (unionEdges B).card
          ≤ (U_S ∪ (Finset.univ \ S).biUnion (fun i => (pairEdges (B i)).erase (e i))).card :=
            Finset.card_le_card hsub
      _ ≤ U_S.card + ((Finset.univ \ S).biUnion (fun i => (pairEdges (B i)).erase (e i))).card :=
            Finset.card_union_le _ _
      _ ≤ U_S.card + ∑ i ∈ Finset.univ \ S, ((pairEdges (B i)).erase (e i)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
      _ = U_S.card + ∑ _i ∈ Finset.univ \ S, (k.choose 2 - 1) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_erase_of_mem (he i), card_pairEdges, hcard i]
      _ = U_S.card + (r - S.card) * (k.choose 2 - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ S),
              Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard_le, ?_⟩
  rw [← pow_mul, ← pow_add, mul_comm (k.choose 2 - 1) (r - S.card), add_comm]
  exact pow_le_pow_of_le_one hq0.le hq1 hcard_le

end ChifExact

end
