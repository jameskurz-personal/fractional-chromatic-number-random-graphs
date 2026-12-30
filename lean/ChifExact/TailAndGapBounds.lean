module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Pillar 6: Janson–Ruciński Recursive Factorial Moments, Hypergeometric Transfer, and Heckel Integrality-Gap Phase Transition

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Lemma 4.1, eq. (20), and Corollary 1.4's
Heckel integrality-gap phase transition at `p_c = 1 - e^{-2}`:

1. `janson_rucinski_recursive_factorial_moment`: full finite product-Bernoulli proof of the manuscript
   Lemma 4.1 eq. (30), `E[1_{G_D} ∏_{j=0}^{r-1} (X - j D)_+] ≤ μ^r` via coordinate-disjoint
   factorization and induction on `r`.
2. `factorial_moment_upper_tail_moderate`: Markov upper-tail inequalities from eq. (30) giving
   `P(X ≥ μ + t, G_D) ≤ exp(-t^2 / (12 D μ))` for `2 D ≤ t ≤ μ` and
   `P(X ≥ μ + t, G_D) ≤ exp(-t^2 / (8 D μ))` for `6 D ≤ t ≤ μ` (Lemma 4.1(1)).
3. `factorial_moment_upper_tail_large_and_sparse`: Markov upper-tail bounds
   `P(X ≥ r D + e μ, G_D) ≤ exp(-r)` and `P(X ≥ r D, G_D) ≤ μ^r / (r! D^r)` (Lemma 4.1(2)–(3)).
4. `hypergeom_nonedge_le_binom_power`: exact eq. (20) transfer
   `C(N - e, m) / C(N, m) ≤ (1 - m / N)^e` from `G(n, p_n)` to `G(n, m)`.
5. `heckel_threshold_iff`: exact equivalence `θ_c(p) = 2 / ln(1 / (1 - p)) < 1 ↔ 1 - e^{-2} < p`
   and `1 ≤ θ_c(p) ↔ p ≤ 1 - e^{-2}`.
6. `heckel_subcritical_root_zero`: for all `0 < p ≤ 1 - e^{-2}` and `Δ ∈ [0, 1)`, Heckel's
   function satisfies `h(0) ≤ 0` (forcing `x₀ = 0` identically in the subcritical/critical regime).
7. `heckel_supercritical_collapse`: for `1 - e^{-2} < p < 1` and `0 ≤ Δ < 1 - θ_c(p)`,
   `h(Δ) = 0` and `h(x) > 0` strictly for all `x ∈ [0, Δ)` (forcing `x₀ = Δ` and gap collapse).
8. `integrality_gap_reciprocal_and_continuity`: exact reciprocal gap identity, positivity below
   `θ_c(p)`, exact zero collapse at `x₀ = θ - θ_c(p)`, and continuous vanishing as `θ ↑ θ_c(p)`.
-/

@[expose] public section

namespace ChifExact

open Finset
open scoped Classical

/-! ### Core Finite-Probability, Factorial-Moment, and Heckel Definitions -/

/-- Product-Bernoulli probability law on `Ω → Bool` with marginal probabilities `q : Ω → ℝ`. -/
def bernLaw {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (ξ : Ω → Bool) : ℝ :=
  ∏ e : Ω, if ξ e then q e else 1 - q e

/-- Finite expectation `∑ ω, P ω * f ω` over an arbitrary `[Fintype α]`. -/
def finExpect {α : Type*} [Fintype α] (P : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ ω : α, P ω * f ω

/-- Finite probability `∑ ω with E ω, P ω` over an arbitrary `[Fintype α]`. -/
noncomputable def finProb {α : Type*} [Fintype α] (P : α → ℝ) (E : α → Prop) : ℝ :=
  ∑ ω ∈ univ.filter E, P ω

/-- Product indicator `∏_{e ∈ A} ξ_e` as a real `0`/`1` indicator on `Ω → Bool`. -/
noncomputable def setInd {Ω : Type*} (A : Finset Ω) (ξ : Ω → Bool) : ℝ :=
  if ∀ e ∈ A, ξ e = true then 1 else 0

/-- Sum `X(ξ) = ∑_{A ∈ ℱ} I_A(ξ)` of subset indicators. -/
noncomputable def familySum {Ω : Type*} (ℱ : Finset (Finset Ω)) (ξ : Ω → Bool) : ℝ :=
  ∑ A ∈ ℱ, setInd A ξ

/-- Bounded-overlap event `G_D`: every active `A ∈ ℱ` overlaps at most `D` active sets `B ∈ ℱ`. -/
def boundedOverlap {Ω : Type*} [DecidableEq Ω]
    (ℱ : Finset (Finset Ω)) (D : ℝ) (ξ : Ω → Bool) : Prop :=
  ∀ A ∈ ℱ, setInd A ξ = 1 →
    ∑ B ∈ ℱ.filter (fun B => (A ∩ B).Nonempty), setInd B ξ ≤ D

/-- Positive-part `D`-shifted falling product `∏_{j=0}^{r-1} max 0 (x - j * D)`. -/
def fallingPos (x D : ℝ) (r : ℕ) : ℝ :=
  ∏ j ∈ range r, max 0 (x - (j : ℝ) * D)

/-- Critical phase threshold `θ_c(p) = 2 log_b e = 2 / ln(1 / (1 - p))`. -/
noncomputable def thetaCrit (p : ℝ) : ℝ :=
  2 / Real.log (1 / (1 - p))

/-- Heckel's equation function `h(x) = (1 - Δ + x) log_b(1 - Δ + x) + (Δ - x)(1 - Δ) / 2`. -/
noncomputable def heckelH (b Δ x : ℝ) : ℝ :=
  (1 - Δ + x) * (Real.log (1 - Δ + x) / Real.log b) + (Δ - x) * (1 - Δ) / 2

/-! ### Helper Lemmas for Product-Bernoulli Laws -/

lemma bernLaw_nonneg {Ω : Type*} [Fintype Ω] {q : Ω → ℝ}
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) (ξ : Ω → Bool) :
    0 ≤ bernLaw q ξ := by
  unfold bernLaw
  refine Finset.prod_nonneg fun e _ => ?_
  cases ξ e
  · simpa using sub_nonneg.mpr (hq1 e)
  · simpa using hq0 e

lemma bernLaw_sum_eq_one {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) :
    ∑ ξ : Ω → Bool, bernLaw q ξ = 1 := by
  unfold bernLaw
  have h := Fintype.prod_sum (fun e (b : Bool) => if b then q e else 1 - q e)
  rw [← h]
  refine Finset.prod_eq_one fun e _ => ?_
  simp

lemma bernLaw_indep_expect {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (A : Finset Ω) (f g : (Ω → Bool) → ℝ)
    (hf : ∀ ξ₁ ξ₂ : Ω → Bool, (∀ e ∈ A, ξ₁ e = ξ₂ e) → f ξ₁ = f ξ₂)
    (hg : ∀ ξ₁ ξ₂ : Ω → Bool, (∀ e ∉ A, ξ₁ e = ξ₂ e) → g ξ₁ = g ξ₂) :
    finExpect (bernLaw q) (fun ξ => f ξ * g ξ)
      = finExpect (bernLaw q) f * finExpect (bernLaw q) g := by
  let eSplit : (Ω → Bool) ≃ ({e : Ω // e ∈ A} → Bool) × ({e : Ω // e ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun e : Ω => e ∈ A) (fun _ : Ω => Bool)
  let extA : ({e : Ω // e ∈ A} → Bool) → (Ω → Bool) := fun ξ₁ e =>
    if h : e ∈ A then ξ₁ ⟨e, h⟩ else false
  let extAc : ({e : Ω // e ∉ A} → Bool) → (Ω → Bool) := fun ξ₂ e =>
    if h : e ∉ A then ξ₂ ⟨e, h⟩ else false
  let pA : ({e : Ω // e ∈ A} → Bool) → ℝ := bernLaw (fun e : {e : Ω // e ∈ A} => q e.1)
  let pAc : ({e : Ω // e ∉ A} → Bool) → ℝ := bernLaw (fun e : {e : Ω // e ∉ A} => q e.1)
  have hlaw : ∀ ξ : Ω → Bool, bernLaw q ξ = pA (eSplit ξ).1 * pAc (eSplit ξ).2 := by
    intro ξ
    have h := (Fintype.prod_subtype_mul_prod_subtype (fun e : Ω => e ∈ A)
      (fun e => if ξ e then q e else 1 - q e)).symm
    have h1 : (∏ i ∈ @univ {e : Ω // e ∈ A} (Subtype.fintype fun e => e ∈ A),
        if ξ i.1 then q i.1 else 1 - q i.1) = pA (eSplit ξ).1 := by
      unfold pA bernLaw
      refine Finset.prod_congr (by ext x; simp) fun x _ => rfl
    have h2 : (∏ i ∈ @univ {e : Ω // e ∉ A} (Subtype.fintype fun e => e ∉ A),
        if ξ i.1 then q i.1 else 1 - q i.1) = pAc (eSplit ξ).2 := by
      unfold pAc bernLaw
      refine Finset.prod_congr (by ext x; simp) fun x _ => rfl
    rw [h1, h2] at h
    exact h
  have hf_eq : ∀ ξ : Ω → Bool, f ξ = f (extA (eSplit ξ).1) := by
    intro ξ
    refine hf ξ (extA (eSplit ξ).1) fun e he => ?_
    simp [extA, eSplit, he]
  have hg_eq : ∀ ξ : Ω → Bool, g ξ = g (extAc (eSplit ξ).2) := by
    intro ξ
    refine hg ξ (extAc (eSplit ξ).2) fun e he => ?_
    simp [extAc, eSplit, he]
  have hsum_fg :
      finExpect (bernLaw q) (fun ξ => f ξ * g ξ)
        = (∑ ξ₁, pA ξ₁ * f (extA ξ₁)) * (∑ ξ₂, pAc ξ₂ * g (extAc ξ₂)) := by
    unfold finExpect
    rw [Fintype.sum_equiv eSplit _ (fun p => (pA p.1 * f (extA p.1)) * (pAc p.2 * g (extAc p.2)))]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro ξ
      dsimp only
      rw [hlaw ξ, hf_eq ξ, hg_eq ξ]
      ring
  have hsum_f : finExpect (bernLaw q) f = ∑ ξ₁, pA ξ₁ * f (extA ξ₁) := by
    unfold finExpect
    rw [Fintype.sum_equiv eSplit _ (fun p => (pA p.1 * f (extA p.1)) * pAc p.2)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hone : ∑ ξ₂, pAc ξ₂ = 1 := by
        convert bernLaw_sum_eq_one (fun e : {e : Ω // e ∉ A} => q e.1)
      simp_rw [hone, mul_one]
    · intro ξ
      rw [hlaw ξ, hf_eq ξ]
      ring
  have hsum_g : finExpect (bernLaw q) g = ∑ ξ₂, pAc ξ₂ * g (extAc ξ₂) := by
    unfold finExpect
    rw [Fintype.sum_equiv eSplit _ (fun p => pA p.1 * (pAc p.2 * g (extAc p.2)))]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hone : ∑ ξ₁, pA ξ₁ = 1 := by
        convert bernLaw_sum_eq_one (fun e : {e : Ω // e ∈ A} => q e.1)
      rw [hone, one_mul]
    · intro ξ
      rw [hlaw ξ, hg_eq ξ]
      ring
  rw [hsum_fg, hsum_f, hsum_g]

lemma setInd_nonneg {Ω : Type*} (A : Finset Ω) (ξ : Ω → Bool) : 0 ≤ setInd A ξ := by
  unfold setInd; split_ifs <;> norm_num

lemma familySum_nonneg {Ω : Type*} (ℱ : Finset (Finset Ω)) (ξ : Ω → Bool) :
    0 ≤ familySum ℱ ξ :=
  Finset.sum_nonneg fun A _ => setInd_nonneg A ξ

lemma fallingPos_nonneg (x D : ℝ) (r : ℕ) : 0 ≤ fallingPos x D r :=
  Finset.prod_nonneg fun _ _ => le_max_left 0 _

lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma fallingPos_succ (x D : ℝ) (r : ℕ) :
    fallingPos x D (r + 1) = max 0 x * fallingPos (x - D) D r := by
  unfold fallingPos
  rw [Finset.prod_range_succ', mul_comm]
  have h0 : max 0 (x - ((0 : ℕ) : ℝ) * D) = max 0 x := by simp
  rw [h0]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring_nf

/-! ### Theorem 1: Janson–Ruciński Recursive Factorial-Moment Inequality (Lemma 4.1) -/

theorem janson_rucinski_recursive_factorial_moment {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (D : ℝ) (r : ℕ) :
    ∀ ℱ : Finset (Finset Ω),
      finExpect (bernLaw q) (fun ξ =>
        (if boundedOverlap ℱ D ξ then (1 : ℝ) else 0) * fallingPos (familySum ℱ ξ) D r)
        ≤ (finExpect (bernLaw q) (familySum ℱ)) ^ r := by
  induction r with
  | zero =>
    intro ℱ
    unfold fallingPos finExpect
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero]
    calc
      ∑ ξ : Ω → Bool, bernLaw q ξ * (if boundedOverlap ℱ D ξ then (1 : ℝ) else 0)
          ≤ ∑ ξ : Ω → Bool, bernLaw q ξ := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            have hnn := bernLaw_nonneg hq0 hq1 ξ
            split_ifs <;> linarith
      _ = 1 := by convert bernLaw_sum_eq_one q
  | succ r ih =>
    intro ℱ
    let μ : ℝ := finExpect (bernLaw q) (familySum ℱ)
    have hμ_nn : 0 ≤ μ :=
      Finset.sum_nonneg fun ξ _ => mul_nonneg (bernLaw_nonneg hq0 hq1 ξ) (familySum_nonneg ℱ ξ)
    have hpointwise : ∀ ξ : Ω → Bool,
        (if boundedOverlap ℱ D ξ then (1 : ℝ) else 0) * fallingPos (familySum ℱ ξ) D (r + 1)
          ≤ ∑ A ∈ ℱ, setInd A ξ
              * ((if boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ then (1 : ℝ) else 0)
                  * fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r) := by
      intro ξ
      rw [fallingPos_succ, max_eq_right (familySum_nonneg ℱ ξ)]
      unfold familySum
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun A hA => ?_
      have hterm_nn : 0 ≤ setInd A ξ *
          ((if boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ then (1 : ℝ) else 0)
            * fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r) := by
        refine mul_nonneg (setInd_nonneg A ξ) (mul_nonneg ?_ (fallingPos_nonneg _ _ _))
        split_ifs <;> norm_num
      by_cases hG : boundedOverlap ℱ D ξ
      · by_cases hIA : setInd A ξ = 1
        · have hGA : boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ := by
            intro A' hA' hIA'
            have hA'ℱ := (Finset.mem_filter.mp hA').1
            calc
              ∑ B ∈ (ℱ.filter (fun B => Disjoint A B)).filter (fun B => (A' ∩ B).Nonempty),
                  setInd B ξ
                  ≤ ∑ B ∈ ℱ.filter (fun B => (A' ∩ B).Nonempty), setInd B ξ :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (fun B hB => by
                        rcases Finset.mem_filter.mp hB with ⟨hB1, hB2⟩
                        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB1).1, hB2⟩)
                      (fun B _ _ => setInd_nonneg B ξ)
              _ ≤ D := hG A' hA'ℱ hIA'
          have hsplit :
              familySum ℱ ξ
                = familySum (ℱ.filter (fun B => Disjoint A B)) ξ
                  + ∑ B ∈ ℱ.filter (fun B => (A ∩ B).Nonempty), setInd B ξ := by
            unfold familySum
            have hunion :
                ℱ = ℱ.filter (fun B => Disjoint A B) ∪ ℱ.filter (fun B => (A ∩ B).Nonempty) := by
              ext B
              simp only [Finset.mem_union, Finset.mem_filter, Finset.disjoint_iff_inter_eq_empty,
                ← Finset.ne_empty_iff_nonempty]
              tauto
            have hdisj :
                Disjoint (ℱ.filter (fun B => Disjoint A B))
                  (ℱ.filter (fun B => (A ∩ B).Nonempty)) := by
              refine Finset.disjoint_left.mpr fun B hB1 hB2 => ?_
              have h1 := Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp hB1).2
              have h2 := Finset.ne_empty_iff_nonempty.mpr (Finset.mem_filter.mp hB2).2
              exact h2 h1
            conv_lhs => rw [hunion]
            rw [Finset.sum_union hdisj]
          have hX_le : familySum ℱ ξ - D ≤ familySum (ℱ.filter (fun B => Disjoint A B)) ξ := by
            have hDle := hG A hA hIA
            linarith
          have hfall_le :
              fallingPos (familySum ℱ ξ - D) D r
                ≤ fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r := by
            unfold fallingPos
            refine prod_le_prod_real (fun _ _ => le_max_left 0 _) (fun j _ => ?_)
            exact max_le_max_left 0 (by linarith)
          simp only [hG, hGA, hIA, ↓reduceIte, one_mul]
          exact hfall_le
        · have hIA0 : setInd A ξ = 0 := by
            unfold setInd at hIA ⊢
            split_ifs at hIA ⊢
            · exact (hIA rfl).elim
            · rfl
          simp only [hIA0, mul_zero, zero_mul, le_refl]
      · simp only [hG, ↓reduceIte, zero_mul]
        exact hterm_nn
    have hexp_le :
        finExpect (bernLaw q) (fun ξ =>
          (if boundedOverlap ℱ D ξ then (1 : ℝ) else 0) * fallingPos (familySum ℱ ξ) D (r + 1))
          ≤ ∑ A ∈ ℱ, finExpect (bernLaw q) (fun ξ =>
              setInd A ξ
                * ((if boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ then (1 : ℝ) else 0)
                    * fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r)) := by
      unfold finExpect
      calc
        ∑ ξ : Ω → Bool, bernLaw q ξ *
            ((if boundedOverlap ℱ D ξ then (1 : ℝ) else 0) * fallingPos (familySum ℱ ξ) D (r + 1))
            ≤ ∑ ξ : Ω → Bool, bernLaw q ξ *
                ∑ A ∈ ℱ, setInd A ξ
                  * ((if boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ then (1 : ℝ) else 0)
                      * fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r) :=
              Finset.sum_le_sum fun ξ _ =>
                mul_le_mul_of_nonneg_left (hpointwise ξ) (bernLaw_nonneg hq0 hq1 ξ)
        _ = ∑ ξ : Ω → Bool, ∑ A ∈ ℱ, bernLaw q ξ *
                (setInd A ξ
                  * ((if boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ then (1 : ℝ) else 0)
                      * fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r)) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ A ∈ ℱ, ∑ ξ : Ω → Bool, bernLaw q ξ *
                (setInd A ξ
                  * ((if boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ then (1 : ℝ) else 0)
                      * fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r)) :=
              Finset.sum_comm
    have hterm_indep : ∀ A ∈ ℱ,
        finExpect (bernLaw q) (fun ξ =>
          setInd A ξ
            * ((if boundedOverlap (ℱ.filter (fun B => Disjoint A B)) D ξ then (1 : ℝ) else 0)
                * fallingPos (familySum (ℱ.filter (fun B => Disjoint A B)) ξ) D r))
          ≤ finExpect (bernLaw q) (setInd A) * μ ^ r := by
      intro A _
      let ℱA := ℱ.filter (fun B => Disjoint A B)
      have hfA : ∀ ξ₁ ξ₂ : Ω → Bool, (∀ e ∈ A, ξ₁ e = ξ₂ e) → setInd A ξ₁ = setInd A ξ₂ := by
        intro ξ₁ ξ₂ h
        unfold setInd
        have hiff : (∀ e ∈ A, ξ₁ e = true) ↔ (∀ e ∈ A, ξ₂ e = true) :=
          ⟨fun h1 e he => h e he ▸ h1 e he, fun h2 e he => (h e he).symm ▸ h2 e he⟩
        simp [hiff]
      have hsetB_eq : ∀ ξ₁ ξ₂ : Ω → Bool, (∀ e ∉ A, ξ₁ e = ξ₂ e) →
          ∀ B ∈ ℱA, setInd B ξ₁ = setInd B ξ₂ := by
        intro ξ₁ ξ₂ h B hB
        have hdisj := (Finset.mem_filter.mp hB).2
        unfold setInd
        have hiff : (∀ e ∈ B, ξ₁ e = true) ↔ (∀ e ∈ B, ξ₂ e = true) := by
          constructor
          · intro h1 e he
            exact h e (Finset.disjoint_right.mp hdisj he) ▸ h1 e he
          · intro h2 e he
            exact (h e (Finset.disjoint_right.mp hdisj he)).symm ▸ h2 e he
        simp [hiff]
      have hgA : ∀ ξ₁ ξ₂ : Ω → Bool, (∀ e ∉ A, ξ₁ e = ξ₂ e) →
          ((if boundedOverlap ℱA D ξ₁ then (1 : ℝ) else 0) * fallingPos (familySum ℱA ξ₁) D r)
            = ((if boundedOverlap ℱA D ξ₂ then (1 : ℝ) else 0) * fallingPos (familySum ℱA ξ₂) D r) := by
        intro ξ₁ ξ₂ h
        have hsum_eq : familySum ℱA ξ₁ = familySum ℱA ξ₂ :=
          Finset.sum_congr rfl fun B hB => hsetB_eq ξ₁ ξ₂ h B hB
        have hG_iff : boundedOverlap ℱA D ξ₁ ↔ boundedOverlap ℱA D ξ₂ := by
          unfold boundedOverlap
          constructor
          · intro h1 A' hA' hIA'
            have hA'eq := hsetB_eq ξ₁ ξ₂ h A' hA'
            have hsum' :
                ∑ B ∈ ℱA.filter (fun B => (A' ∩ B).Nonempty), setInd B ξ₂
                  = ∑ B ∈ ℱA.filter (fun B => (A' ∩ B).Nonempty), setInd B ξ₁ :=
              Finset.sum_congr rfl fun B hB =>
                (hsetB_eq ξ₁ ξ₂ h B (Finset.mem_filter.mp hB).1).symm
            rw [hsum']
            exact h1 A' hA' (hA'eq.trans hIA')
          · intro h2 A' hA' hIA'
            have hA'eq := hsetB_eq ξ₁ ξ₂ h A' hA'
            have hsum' :
                ∑ B ∈ ℱA.filter (fun B => (A' ∩ B).Nonempty), setInd B ξ₁
                  = ∑ B ∈ ℱA.filter (fun B => (A' ∩ B).Nonempty), setInd B ξ₂ :=
              Finset.sum_congr rfl fun B hB =>
                hsetB_eq ξ₁ ξ₂ h B (Finset.mem_filter.mp hB).1
            rw [hsum']
            exact h2 A' hA' (hA'eq.symm.trans hIA')
        simp [hsum_eq, hG_iff]
      rw [bernLaw_indep_expect q A _ _ hfA hgA]
      have hEA_nn : 0 ≤ finExpect (bernLaw q) (setInd A) :=
        Finset.sum_nonneg fun ξ _ => mul_nonneg (bernLaw_nonneg hq0 hq1 ξ) (setInd_nonneg A ξ)
      have hμA_le : finExpect (bernLaw q) (familySum ℱA) ≤ μ := by
        unfold finExpect familySum μ
        refine Finset.sum_le_sum fun ξ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (bernLaw_nonneg hq0 hq1 ξ)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ ℱ)
          (fun B _ _ => setInd_nonneg B ξ)
      have hμA_nn : 0 ≤ finExpect (bernLaw q) (familySum ℱA) :=
        Finset.sum_nonneg fun ξ _ => mul_nonneg (bernLaw_nonneg hq0 hq1 ξ) (familySum_nonneg ℱA ξ)
      have hih := (ih ℱA).trans (pow_le_pow_left₀ hμA_nn hμA_le r)
      exact mul_le_mul_of_nonneg_left hih hEA_nn
    have hsum_A : ∑ A ∈ ℱ, finExpect (bernLaw q) (setInd A) = μ := by
      dsimp only [μ]
      unfold finExpect familySum
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    calc
      finExpect (bernLaw q) (fun ξ =>
          (if boundedOverlap ℱ D ξ then (1 : ℝ) else 0) * fallingPos (familySum ℱ ξ) D (r + 1))
          ≤ ∑ A ∈ ℱ, finExpect (bernLaw q) (setInd A) * μ ^ r :=
            hexp_le.trans (Finset.sum_le_sum hterm_indep)
      _ = (∑ A ∈ ℱ, finExpect (bernLaw q) (setInd A)) * μ ^ r := (Finset.sum_mul _ _ _).symm
      _ = μ * μ ^ r := by rw [hsum_A]
      _ = μ ^ (r + 1) := by rw [pow_succ']

/-! ### Theorem 2: Moderate Upper-Tail Bounds from Factorial Moments (Lemma 4.1(1)) -/

lemma markov_fallingPos {α : Type*} [Fintype α]
    (P : α → ℝ) (X : α → ℝ) (G : α → Prop) (D μ c : ℝ) (r : ℕ)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hc_pos : 0 < c)
    (hmom : finExpect P (fun ω => (if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) ≤ μ ^ r)
    (hlower : ∀ ω, G ω → c ≤ X ω - ((r : ℝ) - 1) * D → (c ^ r ≤ fallingPos (X ω) D r)) :
    ∀ B : α → Prop, (∀ ω, B ω → G ω ∧ c ≤ X ω - ((r : ℝ) - 1) * D) →
      finProb P B ≤ (μ / c) ^ r := by
  intro B hB
  have hcr_pos : 0 < c ^ r := pow_pos hc_pos r
  have h1 : c ^ r * finProb P B
      ≤ finExpect P (fun ω => (if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) := by
    unfold finProb finExpect
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ univ.filter B, c ^ r * P ω
          ≤ ∑ ω ∈ univ.filter B,
              P ω * ((if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have ⟨hGω, hcω⟩ := hB ω (Finset.mem_filter.mp hω).2
            simp only [hGω, ↓reduceIte, one_mul]
            rw [mul_comm (c ^ r)]
            exact mul_le_mul_of_nonneg_left (hlower ω hGω hcω) (hP_nn ω)
      _ ≤ ∑ ω : α, P ω * ((if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
            refine mul_nonneg (hP_nn ω) (mul_nonneg ?_ (fallingPos_nonneg _ _ _))
            split_ifs <;> norm_num
  have h2 : finProb P B ≤ μ ^ r / c ^ r := (le_div_iff₀ hcr_pos).2 (by linarith)
  rwa [div_pow]

theorem factorial_moment_upper_tail_moderate {α : Type*} [Fintype α]
    (P : α → ℝ) (X : α → ℝ) (G : α → Prop) (D μ t : ℝ)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hD : 0 < D) (hμ : 0 < μ) (ht_le : t ≤ μ)
    (hmom : ∀ r : ℕ, 1 ≤ r →
      finExpect P (fun ω => (if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) ≤ μ ^ r) :
    (2 * D ≤ t →
      finProb P (fun ω => μ + t ≤ X ω ∧ G ω) ≤ Real.exp (-t ^ 2 / (12 * D * μ)))
    ∧ (6 * D ≤ t →
      finProb P (fun ω => μ + t ≤ X ω ∧ G ω) ≤ Real.exp (-t ^ 2 / (8 * D * μ))) := by
  have hcore : ∀ (k : ℝ), 0 < k → ∀ (ht : 2 * D ≤ t),
      let r : ℕ := Nat.floor (t / (2 * D))
      k * (t / (2 * D)) ≤ (r : ℝ) →
      finProb P (fun ω => μ + t ≤ X ω ∧ G ω) ≤ Real.exp (-(k / 6) * t ^ 2 / (D * μ)) := by
    intro k hk ht r hr_ge
    have hy1 : (1 : ℝ) ≤ t / (2 * D) := (one_le_div (by linarith)).2 ht
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by
      have hpos : 0 < r := Nat.floor_pos.mpr hy1
      omega)
    have hr_le : (r : ℝ) ≤ t / (2 * D) := Nat.floor_le (by linarith)
    have hrD_le : (r : ℝ) * D ≤ t / 2 := by
      have := mul_le_mul_of_nonneg_right hr_le hD.le
      have heq : t / (2 * D) * D = t / 2 := by field_simp [hD.ne']
      linarith
    have hc_pos : 0 < μ + t / 2 := by linarith
    have hmarkov : finProb P (fun ω => μ + t ≤ X ω ∧ G ω) ≤ (μ / (μ + t / 2)) ^ r := by
      refine markov_fallingPos P X G D μ (μ + t / 2) r hP_nn hc_pos (hmom r hr1) ?_ _ ?_
      · intro ω _ hc
        unfold fallingPos
        calc
          (μ + t / 2) ^ r = ∏ _j ∈ range r, (μ + t / 2) := by
            rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ j ∈ range r, max 0 (X ω - (j : ℝ) * D) := by
            refine prod_le_prod_real (fun _ _ => hc_pos.le) fun j hj => ?_
            have hj_le : (j : ℝ) ≤ (r : ℝ) - 1 := by
              have hj_lt : j < r := Finset.mem_range.mp hj
              have : j + 1 ≤ r := hj_lt
              have hcast : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
              push_cast at hcast
              linarith
            have hstep : μ + t / 2 ≤ X ω - (j : ℝ) * D := by nlinarith
            exact hstep.trans (le_max_right 0 _)
      · intro ω ⟨hX, hG⟩
        exact ⟨hG, by nlinarith⟩
    have hbase : μ / (μ + t / 2) ≤ Real.exp (-(t / (3 * μ))) := by
      have hx_le : t / (2 * μ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h1 : μ / (μ + t / 2) = 1 - (t / 2) / (μ + t / 2) := by
        have h2 : μ * 2 + t ≠ 0 := by linarith
        field_simp [hc_pos.ne', h2]
        ring
      have h2 : 1 - (t / 2) / (μ + t / 2) ≤ Real.exp (-((t / 2) / (μ + t / 2))) := by
        have := Real.add_one_le_exp (-((t / 2) / (μ + t / 2)))
        linarith
      have h3 : t / (3 * μ) ≤ (t / 2) / (μ + t / 2) := by
        rw [div_le_div_iff₀ (by linarith) hc_pos]
        nlinarith
      exact h1.le.trans (h2.trans (Real.exp_le_exp.mpr (by linarith)))
    have hpow : (μ / (μ + t / 2)) ^ r ≤ Real.exp (-((r : ℝ) * (t / (3 * μ)))) := by
      calc
        (μ / (μ + t / 2)) ^ r
            ≤ (Real.exp (-(t / (3 * μ)))) ^ r :=
              pow_le_pow_left₀ (div_nonneg hμ.le hc_pos.le) hbase r
        _ = Real.exp ((r : ℝ) * (-(t / (3 * μ)))) := (Real.exp_natCast_mul r (-(t / (3 * μ)))).symm
        _ = Real.exp (-((r : ℝ) * (t / (3 * μ)))) := by ring_nf
    have hexp_le : (k / 6) * t ^ 2 / (D * μ) ≤ (r : ℝ) * (t / (3 * μ)) := by
      have ht_nn : 0 ≤ t := by linarith
      have h1 : k * (t / (2 * D)) * (t / (3 * μ)) ≤ (r : ℝ) * (t / (3 * μ)) :=
        mul_le_mul_of_nonneg_right hr_ge (div_nonneg ht_nn (by linarith))
      have heq : k * (t / (2 * D)) * (t / (3 * μ)) = (k / 6) * t ^ 2 / (D * μ) := by
        field_simp [hD.ne', hμ.ne']
        ring
      linarith
    have hneg_eq : -(k / 6) * t ^ 2 / (D * μ) = -((k / 6) * t ^ 2 / (D * μ)) := by ring
    exact hmarkov.trans (hpow.trans (Real.exp_le_exp.mpr (by linarith)))
  refine ⟨fun ht2 => ?_, fun ht6 => ?_⟩
  · have hhalf : (1 / 2 : ℝ) * (t / (2 * D)) ≤ (Nat.floor (t / (2 * D)) : ℝ) := by
      have h1 : (1 : ℝ) ≤ t / (2 * D) := (one_le_div (by linarith)).2 ht2
      have hge1 : (1 : ℝ) ≤ (Nat.floor (t / (2 * D)) : ℝ) := by
        exact_mod_cast (Nat.floor_pos.mpr h1)
      have hlt : t / (2 * D) < (Nat.floor (t / (2 * D)) : ℝ) + 1 :=
        Nat.lt_floor_add_one (t / (2 * D))
      linarith
    have h := hcore (1 / 2) (by norm_num) ht2 hhalf
    have heq : -((1 / 2 : ℝ) / 6) * t ^ 2 / (D * μ) = -t ^ 2 / (12 * D * μ) := by
      field_simp [hD.ne', hμ.ne']
      ring
    rwa [heq] at h
  · have h34 : (3 / 4 : ℝ) * (t / (2 * D)) ≤ (Nat.floor (t / (2 * D)) : ℝ) := by
      have h3 : (3 : ℝ) ≤ t / (2 * D) := (le_div_iff₀ (by linarith)).2 (by linarith)
      have hge3 : (3 : ℝ) ≤ (Nat.floor (t / (2 * D)) : ℝ) := by
        have : 3 ≤ Nat.floor (t / (2 * D)) := (Nat.le_floor_iff (by linarith)).2 h3
        exact_mod_cast this
      have hlt : t / (2 * D) < (Nat.floor (t / (2 * D)) : ℝ) + 1 :=
        Nat.lt_floor_add_one (t / (2 * D))
      linarith
    have h := hcore (3 / 4) (by norm_num) (by linarith) h34
    have heq : -((3 / 4 : ℝ) / 6) * t ^ 2 / (D * μ) = -t ^ 2 / (8 * D * μ) := by
      field_simp [hD.ne', hμ.ne']
      ring
    rwa [heq] at h

/-! ### Theorem 3: Large-Deviation & Sparse Upper-Tail Bounds (Lemma 4.1(2)–(3)) -/

theorem factorial_moment_upper_tail_large_and_sparse {α : Type*} [Fintype α]
    (P : α → ℝ) (X : α → ℝ) (G : α → Prop) (D μ : ℝ) (r : ℕ)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hD : 0 < D) (hμ : 0 < μ)
    (hmom : finExpect P (fun ω => (if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) ≤ μ ^ r) :
    (∀ T : ℝ, (r : ℝ) * D + Real.exp 1 * μ ≤ T →
      finProb P (fun ω => T ≤ X ω ∧ G ω) ≤ Real.exp (-(r : ℝ)))
    ∧ finProb P (fun ω => (r : ℝ) * D ≤ X ω ∧ G ω)
        ≤ μ ^ r / ((r.factorial : ℝ) * D ^ r) := by
  refine ⟨fun T hT => ?_, ?_⟩
  · have hc_pos : 0 < Real.exp 1 * μ := mul_pos (Real.exp_pos 1) hμ
    have hmarkov : finProb P (fun ω => T ≤ X ω ∧ G ω) ≤ (μ / (Real.exp 1 * μ)) ^ r := by
      refine markov_fallingPos P X G D μ (Real.exp 1 * μ) r hP_nn hc_pos hmom ?_ _ ?_
      · intro ω _ hc
        unfold fallingPos
        calc
          (Real.exp 1 * μ) ^ r = ∏ _j ∈ range r, (Real.exp 1 * μ) := by
            rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ j ∈ range r, max 0 (X ω - (j : ℝ) * D) := by
            refine prod_le_prod_real (fun _ _ => hc_pos.le) fun j hj => ?_
            have hj_le : (j : ℝ) ≤ (r : ℝ) - 1 := by
              have hj_lt : j < r := Finset.mem_range.mp hj
              have hcast : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj_lt
              push_cast at hcast
              linarith
            have hstep : Real.exp 1 * μ ≤ X ω - (j : ℝ) * D := by nlinarith
            exact hstep.trans (le_max_right 0 _)
      · intro ω ⟨hX, hG⟩
        exact ⟨hG, by nlinarith⟩
    have hsimp : (μ / (Real.exp 1 * μ)) ^ r = Real.exp (-(r : ℝ)) := by
      have h1 : μ / (Real.exp 1 * μ) = Real.exp (-1) := by
        rw [Real.exp_neg]
        field_simp [hμ.ne', (Real.exp_pos 1).ne']
      rw [h1, ← Real.exp_natCast_mul]
      ring_nf
    rwa [hsimp] at hmarkov
  · have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) * D ^ r :=
      mul_pos (by exact_mod_cast Nat.factorial_pos r) (pow_pos hD r)
    have hprod_id :
        ∏ j ∈ range r, (((r - j : ℕ) : ℝ) * D) = (r.factorial : ℝ) * D ^ r := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      have hnat : ∏ j ∈ range r, (r - j) = r.factorial := by
        clear hmom hfac_pos
        induction r with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          rw [ih, Nat.factorial_succ, mul_comm]
      exact_mod_cast hnat
    have h1 : ((r.factorial : ℝ) * D ^ r) * finProb P (fun ω => (r : ℝ) * D ≤ X ω ∧ G ω)
        ≤ finExpect P (fun ω => (if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r) := by
      unfold finProb finExpect
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum
        (g := fun ω => P ω * ((if G ω then (1 : ℝ) else 0) * fallingPos (X ω) D r))
        fun ω hω => ?_).trans ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rcases hω with ⟨hX, hG⟩
        simp only [hG, ↓reduceIte, one_mul]
        rw [mul_comm ((r.factorial : ℝ) * D ^ r)]
        refine mul_le_mul_of_nonneg_left ?_ (hP_nn ω)
        rw [← hprod_id]
        unfold fallingPos
        refine prod_le_prod_real (fun j _ => mul_nonneg (Nat.cast_nonneg _) hD.le) fun j hj => ?_
        have hj_lt : j < r := Finset.mem_range.mp hj
        have hcast : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hj_lt.le
        rw [hcast]
        have hstep : ((r : ℝ) - (j : ℝ)) * D ≤ X ω - (j : ℝ) * D := by nlinarith
        exact hstep.trans (le_max_right 0 _)
      · refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
        refine mul_nonneg (hP_nn ω) (mul_nonneg ?_ (fallingPos_nonneg _ _ _))
        split_ifs <;> norm_num
    exact (le_div_iff₀ hfac_pos).2 (by linarith)

/-! ### Theorem 4: Exact Hypergeometric-to-Binomial Transfer (eq. (20)) -/

theorem hypergeom_nonedge_le_binom_power {N m e : ℕ}
    (hN : 1 ≤ N) (hme : m + e ≤ N) :
    ((N - e).choose m : ℝ) / (N.choose m : ℝ) ≤ (1 - (m : ℝ) / (N : ℝ)) ^ e := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbase_nn : 0 ≤ 1 - (m : ℝ) / (N : ℝ) := by
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m ≤ N by omega)
    have hdiv : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).2 hmN
    linarith
  induction e with
  | zero =>
    have hpos : (0 : ℝ) < (N.choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m ≤ N by omega)
    simp [div_self hpos.ne']
  | succ e ih =>
    have hme' : m + e ≤ N := by omega
    have hpos_N : (0 : ℝ) < (N.choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m ≤ N by omega)
    have hpos_Ne : (0 : ℝ) < ((N - e).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m ≤ N - e by omega)
    have hNe_pos : (0 : ℝ) < ((N - e : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - e by omega)
    have hstep_nat :
        (N - (e + 1)).choose m * (N - e) = (N - e).choose m * (N - e - m) := by
      have hsucc : N - (e + 1) + 1 = N - e := by omega
      have h1 := Nat.choose_mul_succ_eq (N - (e + 1)) m
      rwa [hsucc] at h1
    have hstep_real :
        ((N - (e + 1)).choose m : ℝ) / ((N - e).choose m : ℝ)
          = ((N - e - m : ℕ) : ℝ) / ((N - e : ℕ) : ℝ) := by
      have hcast :
          (((N - (e + 1)).choose m : ℝ) * ((N - e : ℕ) : ℝ))
            = (((N - e).choose m : ℝ) * ((N - e - m : ℕ) : ℝ)) := by exact_mod_cast hstep_nat
      rw [div_eq_div_iff hpos_Ne.ne' hNe_pos.ne']
      linarith
    have hratio_le : ((N - e - m : ℕ) : ℝ) / ((N - e : ℕ) : ℝ) ≤ 1 - (m : ℝ) / (N : ℝ) := by
      have h1 : 1 - (m : ℝ) / (N : ℝ) = ((N : ℝ) - (m : ℝ)) / (N : ℝ) := by
        field_simp [hN_pos.ne']
      rw [h1, div_le_div_iff₀ hNe_pos hN_pos]
      have hcast1 : ((N - e - m : ℕ) : ℝ) = (N : ℝ) - (e : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (show m ≤ N - e by omega), Nat.cast_sub (show e ≤ N by omega)]
      have hcast2 : ((N - e : ℕ) : ℝ) = (N : ℝ) - (e : ℝ) := Nat.cast_sub (show e ≤ N by omega)
      rw [hcast1, hcast2]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      nlinarith
    calc
      ((N - (e + 1)).choose m : ℝ) / (N.choose m : ℝ)
          = (((N - e).choose m : ℝ) / (N.choose m : ℝ))
              * (((N - (e + 1)).choose m : ℝ) / ((N - e).choose m : ℝ)) := by
            field_simp [hpos_N.ne', hpos_Ne.ne']
      _ ≤ (1 - (m : ℝ) / (N : ℝ)) ^ e * (1 - (m : ℝ) / (N : ℝ)) := by
            rw [hstep_real]
            refine mul_le_mul (ih hme') hratio_le (div_nonneg (Nat.cast_nonneg _) hNe_pos.le)
              (pow_nonneg hbase_nn e)
      _ = (1 - (m : ℝ) / (N : ℝ)) ^ (e + 1) := (pow_succ _ e).symm

/-! ### Theorem 5: Exact Heckel Phase-Transition Threshold `p_c = 1 - e^{-2}` (Corollary 1.4) -/

theorem heckel_threshold_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (thetaCrit p < 1 ↔ 1 - Real.exp (-2) < p)
      ∧ (1 ≤ thetaCrit p ↔ p ≤ 1 - Real.exp (-2)) := by
  have hq_pos : 0 < 1 - p := by linarith
  have hb_gt1 : 1 < 1 / (1 - p) := (one_lt_div hq_pos).2 (by linarith)
  have hlogb_pos : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb_gt1
  have h1 : thetaCrit p < 1 ↔ 1 - Real.exp (-2) < p := by
    unfold thetaCrit
    rw [div_lt_one hlogb_pos]
    constructor
    · intro hlt
      have hexp : Real.exp 2 < 1 / (1 - p) := by
        rw [← Real.exp_log (lt_trans zero_lt_one hb_gt1)]
        exact Real.exp_lt_exp.mpr hlt
      have hmul : Real.exp 2 * (1 - p) < 1 := (lt_div_iff₀ hq_pos).1 hexp
      have hinv : 1 - p < Real.exp (-2) := by
        rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2)]
        linarith
      linarith
    · intro hp
      have hinv : 1 - p < Real.exp (-2) := by linarith
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2)] at hinv
      have hmul : Real.exp 2 * (1 - p) < 1 := by linarith
      have hexp : Real.exp 2 < 1 / (1 - p) := (lt_div_iff₀ hq_pos).2 hmul
      have hlog := Real.log_lt_log (Real.exp_pos 2) hexp
      rwa [Real.log_exp] at hlog
  refine ⟨h1, ?_⟩
  constructor
  · intro hge
    by_contra hlt
    push Not at hlt
    linarith [h1.mpr hlt]
  · intro hle
    by_contra hlt
    push Not at hlt
    linarith [h1.mp hlt]

/-! ### Theorem 6: Subcritical / Critical Density `p ≤ 1 - e^{-2}` Forces `h(0) ≤ 0` (`x₀ = 0`) -/

theorem heckel_subcritical_root_zero {p Δ : ℝ}
    (hp0 : 0 < p) (hp_sub : p ≤ 1 - Real.exp (-2)) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1) :
    heckelH (1 / (1 - p)) Δ 0 ≤ 0 := by
  have hp1 : p < 1 := by linarith [Real.exp_pos (-2 : ℝ)]
  have hq_pos : 0 < 1 - p := by linarith
  have hb_gt1 : 1 < 1 / (1 - p) := (one_lt_div hq_pos).2 (by linarith)
  have hlogb_pos : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb_gt1
  have hθ_ge : 1 ≤ thetaCrit p := (heckel_threshold_iff hp0 hp1).2.mpr hp_sub
  have hlogb_le2 : Real.log (1 / (1 - p)) ≤ 2 := by
    unfold thetaCrit at hθ_ge
    exact (one_le_div hlogb_pos).1 hθ_ge
  have hlog_le : Real.log (1 - Δ) ≤ -Δ := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - Δ)
    linarith
  unfold heckelH
  simp only [add_zero, sub_zero]
  have hrewrite :
      (1 - Δ) * (Real.log (1 - Δ) / Real.log (1 / (1 - p))) + Δ * (1 - Δ) / 2
        = ((1 - Δ) / Real.log (1 / (1 - p)))
            * (Real.log (1 - Δ) + Δ * Real.log (1 / (1 - p)) / 2) := by
    field_simp [hlogb_pos.ne']
  rw [hrewrite]
  have hfac_nn : 0 ≤ (1 - Δ) / Real.log (1 / (1 - p)) :=
    div_nonneg (by linarith) hlogb_pos.le
  have hinner_le : Real.log (1 - Δ) + Δ * Real.log (1 / (1 - p)) / 2 ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos hfac_nn hinner_le

/-! ### Theorem 7: Supercritical Density `p > 1 - e^{-2}` Forces Unique Collapse Root `x₀ = Δ` -/

theorem heckel_supercritical_collapse {p Δ : ℝ}
    (hp_sup : 1 - Real.exp (-2) < p) (hp1 : p < 1)
    (hΔ_lt : Δ < 1 - thetaCrit p) :
    heckelH (1 / (1 - p)) Δ Δ = 0
      ∧ ∀ x : ℝ, 0 ≤ x → x < Δ → 0 < heckelH (1 / (1 - p)) Δ x := by
  have hq_pos : 0 < 1 - p := by linarith
  have hexp_lt1 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp0 : 0 < p := by linarith
  have hb_gt1 : 1 < 1 / (1 - p) := (one_lt_div hq_pos).2 (by linarith)
  have hlogb_pos : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb_gt1
  refine ⟨?_, ?_⟩
  · unfold heckelH
    have h1 : 1 - Δ + Δ = 1 := by ring
    have h2 : Δ - Δ = 0 := by ring
    rw [h1, h2, Real.log_one]
    ring
  · intro x hx0 hxlt
    let u : ℝ := 1 - Δ + x
    have hθ_pos : 0 < thetaCrit p := div_pos (by norm_num) hlogb_pos
    have hΔ1 : Δ < 1 := by linarith
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_lt1 : u < 1 := by dsimp [u]; linarith
    have hinv_gt1 : 1 < 1 / u := (one_lt_div hu_pos).2 hu_lt1
    have hlog_inv_lt : Real.log (1 / u) < 1 / u - 1 := by
      have hne : (1 / u : ℝ) ≠ 1 := ne_of_gt hinv_gt1
      exact Real.log_lt_sub_one_of_pos (div_pos zero_lt_one hu_pos) hne
    have hulogu : u - 1 < u * Real.log u := by
      have h1 : Real.log (1 / u) = -Real.log u := by rw [one_div, Real.log_inv]
      rw [h1] at hlog_inv_lt
      have hmul := mul_lt_mul_of_pos_left hlog_inv_lt hu_pos
      have hsimp : u * (1 / u - 1) = 1 - u := by field_simp [hu_pos.ne']
      linarith
    have hslopegt1 : 1 < (1 - Δ) * Real.log (1 / (1 - p)) / 2 := by
      unfold thetaCrit at hΔ_lt
      have h1 : 2 / Real.log (1 / (1 - p)) < 1 - Δ := by linarith
      have h2 := (div_lt_iff₀ hlogb_pos).1 h1
      linarith
    have hinner_pos : 0 < u * Real.log u + (1 - u) * ((1 - Δ) * Real.log (1 / (1 - p)) / 2) := by
      have h1mu_pos : 0 < 1 - u := by linarith
      have hprod : 1 - u < (1 - u) * ((1 - Δ) * Real.log (1 / (1 - p)) / 2) :=
        lt_mul_of_one_lt_right h1mu_pos hslopegt1
      linarith
    unfold heckelH
    have hrewrite :
        (1 - Δ + x) * (Real.log (1 - Δ + x) / Real.log (1 / (1 - p))) + (Δ - x) * (1 - Δ) / 2
          = (u * Real.log u + (1 - u) * ((1 - Δ) * Real.log (1 / (1 - p)) / 2))
              / Real.log (1 / (1 - p)) := by
      dsimp only [u]
      field_simp [hlogb_pos.ne']
      ring
    rw [hrewrite]
    exact div_pos hinner_pos hlogb_pos

/-! ### Theorem 8: Exact Integrality-Gap Reciprocal Algebra & Continuous Collapse -/

theorem integrality_gap_reciprocal_and_continuity {n γ₁ γ₂ p θ x₀ ε : ℝ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    n / γ₁ - n / γ₂ = n * (γ₂ - γ₁) / (γ₁ * γ₂)
      ∧ (θ < thetaCrit p → 0 ≤ x₀ → 0 < thetaCrit p - θ + x₀)
      ∧ (thetaCrit p - θ + (θ - thetaCrit p) = 0)
      ∧ (thetaCrit p - ε < θ → θ ≤ thetaCrit p → |thetaCrit p - θ| < ε) := by
  refine ⟨?_, fun hlt hx0 => by linarith, by ring, fun hlo hhi => ?_⟩
  · field_simp [hγ₁, hγ₂]
  · rw [abs_of_nonneg (by linarith)]
    linarith

end ChifExact

end
