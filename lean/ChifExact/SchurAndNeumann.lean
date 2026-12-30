module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-!
# Pillars 4 & 5: Row-Sum Identity, Deterministic Schur Test, Truncated Neumann Series, and Sherman–Morrison Positivity Certificate

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Lemma 4.3(2) and Section 6:

1. `gram_row_sum_identity`: exact incidence Gram row-sum identity
   `(A' (A')^T 1)_v = k * deg_H(v)` for any `k`-uniform hypergraph `H`.
2. `pertMat_ones_exact`: exact eq. (41) identity
   `(E 1)_v = k * (deg_H(v) / dbar - 1)` where `k = α - 1`.
3. `pertMat_linf_row_sum_bound`: exact row-sum `ℓ_∞ → ℓ_∞` bound
   `∑_u |E_{vu}| ≤ |δ'_v| + (k - 1) * (2 + δ'_v)` (Section 6).
4. `schur_test_symmetric_nonneg`: deterministic Cauchy–Schwarz Schur test
   `‖M x‖_2^2 ≤ R^2 ‖x‖_2^2` for any symmetric nonnegative matrix `M` with row sums `≤ R`.
5. `codeg_deletion_schur_bound`: exact Lemma 4.3(2) codegree-deletion operator-norm bound
   `‖ΔC x‖_2^2 ≤ ((k - 1) * Δ_max)^2 ‖x‖_2^2`.
6. `neumann_truncated_identity`: exact `t`-step finite Neumann telescoping identity
   `w - 1 = ∑_{j=0}^{t-1} (-1)^{j+1} E^j (E 1) + (-1)^t E^t (w - 1)`.
7. `neumann_truncated_linf_certificate`: existence and uniqueness of `w = (I + E)^{-1} 1` under
   `‖E‖_{2→2} ≤ η < 1`, exact `ℓ_∞` error bound
   `|w_v - 1| ≤ ε₁ ∑_{j=0}^{t-1} M^j + √n' η^t ε₁ / (1 - η)`, and strict positivity `w_v > 0`.
8. `sherman_morrison_primal_certificate`: exact Sherman–Morrison rank-1 update yielding strictly
   positive `x > 0`, `u = (A')^T x > 0`, exact coverage `A' u = 1`, and exact weight `|V| / k`
   (Section 6).
-/

@[expose] public section

namespace ChifExact

open Finset
open scoped Classical

/-! ### Core Matrix, Hypergraph Gram, and Perturbation Definitions -/

/-- Vertex degree `d'_v` in a finite hypergraph `H : Finset (Finset V)`. -/
noncomputable def hyperDeg {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter (fun B => v ∈ B)).card

/-- Incidence Gram matrix `(A' (A')^T)_{vu} = #{B ∈ H : v ∈ B ∧ u ∈ B}`. -/
noncomputable def gramMat {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v u : V) : ℝ :=
  ∑ B ∈ H, (if v ∈ B then (1 : ℝ) else 0) * (if u ∈ B then (1 : ℝ) else 0)

/-- Centered symmetric perturbation matrix `E = (1 / dbar) M' - I - ((k - 1) / |V|) J` (eq. (40)). -/
noncomputable def pertMat {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (dbar : ℝ) (k : ℕ) (v u : V) : ℝ :=
  gramMat H v u / dbar - (if v = u then (1 : ℝ) else 0) - ((k : ℝ) - 1) / (Fintype.card V : ℝ)

/-- Off-diagonal codegree matrix `ΔC_{uv}` of a deleted hypergraph `H_del`. -/
noncomputable def offDiagCodeg {V : Type*} [DecidableEq V]
    (H_del : Finset (Finset V)) (v u : V) : ℝ :=
  if v = u then 0 else ((H_del.filter (fun B => v ∈ B ∧ u ∈ B)).card : ℝ)

/-- Matrix-vector product `(M x)_v = ∑_u M_{vu} x_u`. -/
def matVec {V : Type*} [Fintype V] (M : V → V → ℝ) (x : V → ℝ) (v : V) : ℝ :=
  ∑ u : V, M v u * x u

/-- Iterated matrix-vector power `M^n x`. -/
def matPowVec {V : Type*} [Fintype V] (M : V → V → ℝ) : ℕ → (V → ℝ) → (V → ℝ)
  | 0, x => x
  | n + 1, x => matVec M (matPowVec M n x)

/-- Squared Euclidean `ℓ_2` norm `∑_v x_v^2`. -/
def l2Sq {V : Type*} [Fintype V] (x : V → ℝ) : ℝ :=
  ∑ v : V, (x v) ^ 2

/-! ### Theorem 1: Exact Gram Row-Sum Identity `(A' (A')^T 1)_v = k * d'_v` -/

theorem gram_row_sum_identity {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (k : ℕ) (hunif : ∀ B ∈ H, B.card = k) (v : V) :
    ∑ u : V, gramMat H v u = (k : ℝ) * (hyperDeg H v : ℝ) := by
  unfold gramMat hyperDeg
  rw [Finset.sum_comm]
  calc
    ∑ B ∈ H, ∑ u : V, (if v ∈ B then (1 : ℝ) else 0) * (if u ∈ B then (1 : ℝ) else 0)
        = ∑ B ∈ H, (if v ∈ B then (1 : ℝ) else 0) * ∑ u : V, (if u ∈ B then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun B _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ B ∈ H, (if v ∈ B then (1 : ℝ) else 0) * (k : ℝ) := by
          refine Finset.sum_congr rfl fun B hB => ?_
          congr 1
          rw [← Finset.sum_filter]
          have hfilt : univ.filter (fun u : V => u ∈ B) = B := by ext u; simp
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, hunif B hB]
    _ = (∑ B ∈ H, if v ∈ B then (1 : ℝ) else 0) * (k : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (k : ℝ) * ((H.filter (fun B => v ∈ B)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]

/-! ### Theorem 2: Exact Perturbation Action `(E 1)_v = k * δ'_v` (eq. (41)) -/

theorem pertMat_ones_exact {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Finset (Finset V)) (dbar : ℝ) (hdbar : dbar ≠ 0) (k : ℕ)
    (hunif : ∀ B ∈ H, B.card = k) (v : V) :
    matVec (pertMat H dbar k) (fun _ => 1) v = (k : ℝ) * ((hyperDeg H v : ℝ) / dbar - 1) := by
  unfold matVec pertMat
  simp only [mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    gram_row_sum_identity H k hunif v]
  have hI : ∑ u : V, (if v = u then (1 : ℝ) else 0) = 1 := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hJ : ∑ _u : V, ((k : ℝ) - 1) / (Fintype.card V : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  rw [hI, hJ]
  field_simp [hdbar]
  ring

/-! ### Theorem 3: Exact `ℓ_∞ → ℓ_∞` Row-Sum Bound on `E` (Section 6) -/

theorem pertMat_linf_row_sum_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Finset (Finset V)) (dbar : ℝ) (hdbar : 0 < dbar) (k : ℕ) (hk : 1 ≤ k)
    (hunif : ∀ B ∈ H, B.card = k) (v : V) :
    let δv : ℝ := (hyperDeg H v : ℝ) / dbar - 1
    ∑ u : V, |pertMat H dbar k v u| ≤ |δv| + ((k : ℝ) - 1) * (2 + δv) := by
  intro δv
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hc_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) / (Fintype.card V : ℝ) :=
    div_nonneg hk_nn hcard_pos.le
  have hgram_nn : ∀ u : V, 0 ≤ gramMat H v u := by
    intro u
    unfold gramMat
    refine Finset.sum_nonneg fun B _ => ?_
    split_ifs <;> norm_num
  have hgram_diag : gramMat H v v = (hyperDeg H v : ℝ) := by
    unfold gramMat hyperDeg
    have hcongr : ∀ B ∈ H,
        (if v ∈ B then (1 : ℝ) else 0) * (if v ∈ B then (1 : ℝ) else 0)
          = if v ∈ B then (1 : ℝ) else 0 := by
      intro B _; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hsplit :
      ∑ u : V, |pertMat H dbar k v u|
        = |pertMat H dbar k v v| + ∑ u ∈ univ.erase v, |pertMat H dbar k v u| := by
    rw [← Finset.add_sum_erase univ (fun u => |pertMat H dbar k v u|) (Finset.mem_univ v)]
  have hdiag_bound :
      |pertMat H dbar k v v| ≤ |δv| + ((k : ℝ) - 1) / (Fintype.card V : ℝ) := by
    unfold pertMat
    simp only [↓reduceIte, hgram_diag]
    have h1 := abs_sub δv (((k : ℝ) - 1) / (Fintype.card V : ℝ))
    rwa [abs_of_nonneg hc_nn] at h1
  have hoff_bound :
      ∑ u ∈ univ.erase v, |pertMat H dbar k v u|
        ≤ (∑ u ∈ univ.erase v, gramMat H v u / dbar)
          + ∑ _u ∈ univ.erase v, ((k : ℝ) - 1) / (Fintype.card V : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hne : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    unfold pertMat
    simp only [hne, ↓reduceIte, sub_zero]
    have h1 := abs_sub (gramMat H v u / dbar) (((k : ℝ) - 1) / (Fintype.card V : ℝ))
    rw [abs_of_nonneg (div_nonneg (hgram_nn u) hdbar.le), abs_of_nonneg hc_nn] at h1
    exact h1
  have hoff_gram :
      ∑ u ∈ univ.erase v, gramMat H v u / dbar = ((k : ℝ) - 1) * (1 + δv) := by
    have htot :
        gramMat H v v + ∑ u ∈ univ.erase v, gramMat H v u = (k : ℝ) * (hyperDeg H v : ℝ) := by
      rw [Finset.add_sum_erase univ (fun u => gramMat H v u) (Finset.mem_univ v),
        gram_row_sum_identity H k hunif v]
    have hsum_off : ∑ u ∈ univ.erase v, gramMat H v u = ((k : ℝ) - 1) * (hyperDeg H v : ℝ) := by
      rw [hgram_diag] at htot
      linarith
    rw [← Finset.sum_div, hsum_off]
    dsimp only [δv]
    field_simp [hdbar.ne']
    ring
  have hconst_sum :
      ((k : ℝ) - 1) / (Fintype.card V : ℝ)
        + ∑ _u ∈ univ.erase v, ((k : ℝ) - 1) / (Fintype.card V : ℝ)
        = (k : ℝ) - 1 := by
    rw [Finset.add_sum_erase univ (fun _ => ((k : ℝ) - 1) / (Fintype.card V : ℝ))
      (Finset.mem_univ v)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  linarith

/-! ### Theorem 4: Deterministic Schur Test for Symmetric Nonnegative Matrices -/

theorem schur_test_symmetric_nonneg {V : Type*} [Fintype V]
    (M : V → V → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hnn : ∀ u v : V, 0 ≤ M u v)
    (hsym : ∀ u v : V, M u v = M v u)
    (hrow : ∀ u : V, ∑ v : V, M u v ≤ R)
    (x : V → ℝ) :
    l2Sq (matVec M x) ≤ R ^ 2 * l2Sq x := by
  unfold l2Sq matVec
  have hrow_cs : ∀ u : V,
      (∑ v : V, M u v * x v) ^ 2 ≤ R * ∑ v : V, M u v * (x v) ^ 2 := by
    intro u
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset V))
      (f := fun v => Real.sqrt (M u v))
      (g := fun v => Real.sqrt (M u v) * x v)
    have hfg : ∑ v : V, Real.sqrt (M u v) * (Real.sqrt (M u v) * x v)
        = ∑ v : V, M u v * x v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hnn u v)]
    have hf2 : ∑ v : V, (Real.sqrt (M u v)) ^ 2 = ∑ v : V, M u v := by
      refine Finset.sum_congr rfl fun v _ => Real.sq_sqrt (hnn u v)
    have hg2 : ∑ v : V, (Real.sqrt (M u v) * x v) ^ 2 = ∑ v : V, M u v * (x v) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => by rw [mul_pow, Real.sq_sqrt (hnn u v)]
    rw [hfg, hf2, hg2] at hcs
    have hg2_nn : 0 ≤ ∑ v : V, M u v * (x v) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (hnn u v) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrow u) hg2_nn)
  calc
    ∑ u : V, (∑ v : V, M u v * x v) ^ 2
        ≤ ∑ u : V, R * ∑ v : V, M u v * (x v) ^ 2 :=
          Finset.sum_le_sum fun u _ => hrow_cs u
    _ = R * ∑ u : V, ∑ v : V, M u v * (x v) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = R * ∑ v : V, ∑ u : V, M u v * (x v) ^ 2 := by rw [Finset.sum_comm]
    _ = R * ∑ v : V, (∑ u : V, M v u) * (x v) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by rw [hsym u v]
    _ ≤ R * ∑ v : V, R * (x v) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hR
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (hrow v) (sq_nonneg _)
    _ = R ^ 2 * ∑ v : V, (x v) ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, sq]

/-! ### Theorem 5: Codegree-Deletion Schur Operator-Norm Bound (Lemma 4.3(2)) -/

theorem codeg_deletion_schur_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H_del : Finset (Finset V)) (k : ℕ) (hk : 1 ≤ k) (Δ_max : ℝ) (hΔ : 0 ≤ Δ_max)
    (hcard : ∀ B ∈ H_del, B.card ≤ k)
    (hdeg : ∀ v : V, (hyperDeg H_del v : ℝ) ≤ Δ_max)
    (x : V → ℝ) :
    (∀ u : V, ∑ v : V, offDiagCodeg H_del u v ≤ ((k : ℝ) - 1) * (hyperDeg H_del u : ℝ))
      ∧ l2Sq (matVec (offDiagCodeg H_del) x)
          ≤ (((k : ℝ) - 1) * Δ_max) ^ 2 * l2Sq x := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hrow_exact : ∀ u : V,
      ∑ v : V, offDiagCodeg H_del u v ≤ ((k : ℝ) - 1) * (hyperDeg H_del u : ℝ) := by
    intro u
    unfold offDiagCodeg hyperDeg
    have hsum :
        ∑ v : V, (if u = v then (0 : ℝ) else ((H_del.filter (fun B => u ∈ B ∧ v ∈ B)).card : ℝ))
          = ∑ B ∈ H_del.filter (fun B => u ∈ B), ((B.erase u).card : ℝ) := by
      have h1 : ∀ v : V,
          (if u = v then (0 : ℝ) else ((H_del.filter (fun B => u ∈ B ∧ v ∈ B)).card : ℝ))
            = ∑ B ∈ H_del.filter (fun B => u ∈ B), if v ∈ B.erase u then (1 : ℝ) else 0 := by
        intro v
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte, Finset.notMem_erase, Finset.sum_const_zero]
        · simp only [huv, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext B
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hB, huB, hvB⟩ => ⟨⟨hB, huB⟩, Ne.symm huv, hvB⟩,
            fun ⟨⟨hB, huB⟩, _, hvB⟩ => ⟨hB, huB, hvB⟩⟩
      rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : univ.filter (fun v : V => v ∈ B.erase u) = B.erase u := by ext v; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    calc
      ∑ B ∈ H_del.filter (fun B => u ∈ B), ((B.erase u).card : ℝ)
          ≤ ∑ _B ∈ H_del.filter (fun B => u ∈ B), ((k : ℝ) - 1) := by
            refine Finset.sum_le_sum fun B hB => ?_
            rcases Finset.mem_filter.mp hB with ⟨hBH, huB⟩
            have hle : (B.erase u).card ≤ k - 1 := by
              rw [Finset.card_erase_of_mem huB]
              have := hcard B hBH
              omega
            have hcast : ((B.erase u).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle
            rwa [Nat.cast_sub hk, Nat.cast_one] at hcast
      _ = ((k : ℝ) - 1) * ((H_del.filter (fun B => u ∈ B)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨hrow_exact, ?_⟩
  refine schur_test_symmetric_nonneg (offDiagCodeg H_del) (((k : ℝ) - 1) * Δ_max)
    (mul_nonneg hk_nn hΔ) ?_ ?_ ?_ x
  · intro u v
    unfold offDiagCodeg
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _
  · intro u v
    unfold offDiagCodeg
    by_cases huv : u = v
    · simp [huv]
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      congr 2
      ext B
      simp [and_comm]
  · intro u
    exact (hrow_exact u).trans (mul_le_mul_of_nonneg_left (hdeg u) hk_nn)

/-! ### Helper Lemmas for Finite-Truncation Neumann Series -/

lemma matVec_add {V : Type*} [Fintype V] (M : V → V → ℝ) (x y : V → ℝ) (v : V) :
    matVec M (fun u => x u + y u) v = matVec M x v + matVec M y v := by
  unfold matVec
  simp only [mul_add, Finset.sum_add_distrib]

lemma matVec_smul {V : Type*} [Fintype V] (M : V → V → ℝ) (c : ℝ) (x : V → ℝ) (v : V) :
    matVec M (fun u => c * x u) v = c * matVec M x v := by
  unfold matVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma matPowVec_add {V : Type*} [Fintype V] (M : V → V → ℝ) (n : ℕ) (x y : V → ℝ) :
    ∀ v : V, matPowVec M n (fun u => x u + y u) v = matPowVec M n x v + matPowVec M n y v := by
  induction n with
  | zero => intro v; rfl
  | succ n ih =>
    intro v
    change matVec M (matPowVec M n (fun u => x u + y u)) v = _
    have heq : matPowVec M n (fun u => x u + y u) = fun u => matPowVec M n x u + matPowVec M n y u :=
      funext ih
    rw [heq, matVec_add]
    rfl

lemma matPowVec_smul {V : Type*} [Fintype V] (M : V → V → ℝ) (n : ℕ) (c : ℝ) (x : V → ℝ) :
    ∀ v : V, matPowVec M n (fun u => c * x u) v = c * matPowVec M n x v := by
  induction n with
  | zero => intro v; rfl
  | succ n ih =>
    intro v
    change matVec M (matPowVec M n (fun u => c * x u)) v = _
    have heq : matPowVec M n (fun u => c * x u) = fun u => c * matPowVec M n x u :=
      funext ih
    rw [heq, matVec_smul]
    rfl

lemma l2Sq_nonneg {V : Type*} [Fintype V] (x : V → ℝ) : 0 ≤ l2Sq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Sq_matPowVec_le {V : Type*} [Fintype V] (E : V → V → ℝ) (η : ℝ)
    (hOp2 : ∀ x : V → ℝ, l2Sq (matVec E x) ≤ η ^ 2 * l2Sq x) (n : ℕ) (x : V → ℝ) :
    l2Sq (matPowVec E n x) ≤ (η ^ 2) ^ n * l2Sq x := by
  induction n with
  | zero => simp [matPowVec]
  | succ n ih =>
    change l2Sq (matVec E (matPowVec E n x)) ≤ _
    calc
      l2Sq (matVec E (matPowVec E n x))
          ≤ η ^ 2 * l2Sq (matPowVec E n x) := hOp2 _
      _ ≤ η ^ 2 * ((η ^ 2) ^ n * l2Sq x) := mul_le_mul_of_nonneg_left ih (sq_nonneg η)
      _ = (η ^ 2) ^ (n + 1) * l2Sq x := by ring

lemma matPowVec_linf_le {V : Type*} [Fintype V] (E : V → V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hOpInf : ∀ v : V, ∑ u : V, |E v u| ≤ M) (n : ℕ) (x : V → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ v : V, |x v| ≤ C) :
    ∀ v : V, |matPowVec E n x v| ≤ M ^ n * C := by
  induction n with
  | zero =>
    intro v
    simpa [matPowVec] using hx v
  | succ n ih =>
    intro v
    change |matVec E (matPowVec E n x) v| ≤ M ^ (n + 1) * C
    unfold matVec
    calc
      |∑ u : V, E v u * matPowVec E n x u|
          ≤ ∑ u : V, |E v u * matPowVec E n x u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : V, |E v u| * |matPowVec E n x u| := by
            refine Finset.sum_congr rfl fun u _ => abs_mul _ _
      _ ≤ ∑ u : V, |E v u| * (M ^ n * C) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u) (abs_nonneg _)
      _ = (∑ u : V, |E v u|) * (M ^ n * C) := (Finset.sum_mul _ _ _).symm
      _ ≤ M * (M ^ n * C) :=
            mul_le_mul_of_nonneg_right (hOpInf v) (mul_nonneg (pow_nonneg hM n) hC)
      _ = M ^ (n + 1) * C := by rw [pow_succ', mul_assoc]

lemma sqrt_l2Sq_add_le {V : Type*} [Fintype V] (a b : V → ℝ) :
    Real.sqrt (l2Sq (fun v => a v + b v)) ≤ Real.sqrt (l2Sq a) + Real.sqrt (l2Sq b) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset V)) a b
  have hprod_le : ∑ v : V, a v * b v ≤ Real.sqrt (l2Sq a) * Real.sqrt (l2Sq b) := by
    have hsq : (∑ v : V, a v * b v) ^ 2 ≤ (Real.sqrt (l2Sq a) * Real.sqrt (l2Sq b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (l2Sq_nonneg a), Real.sq_sqrt (l2Sq_nonneg b)]
      exact hcs
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsq_add : l2Sq (fun v => a v + b v) ≤ (Real.sqrt (l2Sq a) + Real.sqrt (l2Sq b)) ^ 2 := by
    have hexp : l2Sq (fun v => a v + b v) = l2Sq a + 2 * (∑ v : V, a v * b v) + l2Sq b := by
      unfold l2Sq
      calc
        ∑ v : V, (a v + b v) ^ 2
            = ∑ v : V, ((a v) ^ 2 + 2 * (a v * b v) + (b v) ^ 2) := by
              refine Finset.sum_congr rfl fun v _ => by ring
        _ = (∑ v : V, (a v) ^ 2) + (∑ v : V, 2 * (a v * b v)) + ∑ v : V, (b v) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ v : V, (a v) ^ 2) + 2 * (∑ v : V, a v * b v) + ∑ v : V, (b v) ^ 2 := by
              rw [← Finset.mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt (l2Sq_nonneg a), Real.sq_sqrt (l2Sq_nonneg b)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_add⟩

/-! ### Theorem 6: Exact `t`-Step Finite Neumann Telescoping Identity (eq. (45)) -/

theorem neumann_truncated_identity {V : Type*} [Fintype V]
    (E : V → V → ℝ) (w : V → ℝ) (hw : ∀ v : V, w v + matVec E w v = 1) (t : ℕ) (v : V) :
    w v - 1
      = (∑ j ∈ range t, (-1 : ℝ) ^ (j + 1) * matPowVec E j (matVec E (fun _ => 1)) v)
        + (-1 : ℝ) ^ t * matPowVec E t (fun u => w u - 1) v := by
  have hstep : ∀ u : V, w u - 1 = (-1 : ℝ) * matVec E (fun _ => 1) u
      + (-1 : ℝ) * matVec E (fun z => w z - 1) u := by
    intro u
    have hlin : matVec E w u = matVec E (fun _ => 1) u + matVec E (fun z => w z - 1) u := by
      have hdecomp : w = fun z => (1 : ℝ) + (w z - 1) := by ext z; ring
      conv_lhs => rw [hdecomp]
      exact matVec_add E (fun _ => 1) (fun z => w z - 1) u
    linarith [hw u]
  induction t generalizing v with
  | zero => simp [matPowVec]
  | succ t ih =>
    rw [ih v, Finset.sum_range_succ, add_assoc]
    congr 1
    have heq : matPowVec E t (fun u => w u - 1) v
        = (-1 : ℝ) * matPowVec E t (matVec E (fun _ => 1)) v
          + (-1 : ℝ) * matPowVec E (t + 1) (fun u => w u - 1) v := by
      have hfun : (fun u => w u - 1) =
          (fun u => (-1 : ℝ) * matVec E (fun _ => 1) u
            + (-1 : ℝ) * matVec E (fun z => w z - 1) u) := funext hstep
      conv_lhs => rw [hfun]
      rw [matPowVec_add, matPowVec_smul, matPowVec_smul]
      have hcomm : ∀ n : ℕ, ∀ x : V → ℝ, ∀ u : V,
          matPowVec E n (matVec E x) u = matPowVec E (n + 1) x u := by
        intro n
        induction n with
        | zero => intro x u; rfl
        | succ n ihn =>
          intro x u
          change matVec E (matPowVec E n (matVec E x)) u = matVec E (matPowVec E (n + 1) x) u
          congr 1
          exact funext (ihn x)
      rw [hcomm t (fun z => w z - 1) v]
    rw [heq]
    ring

/-! ### Theorem 7: Finite-Truncation Neumann Existence, Uniqueness, `ℓ_∞` Bound & Positivity -/

theorem neumann_truncated_linf_certificate {V : Type*} [Fintype V]
    (E : V → V → ℝ) (η M ε₁ : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁)
    (hOp2 : ∀ x : V → ℝ, l2Sq (matVec E x) ≤ η ^ 2 * l2Sq x)
    (hOpInf : ∀ v : V, ∑ u : V, |E v u| ≤ M)
    (hE1 : ∀ v : V, |matVec E (fun _ => 1) v| ≤ ε₁)
    (t : ℕ) :
    (∃! w : V → ℝ, ∀ v : V, w v + matVec E w v = 1)
      ∧ ∀ w : V → ℝ, (∀ v : V, w v + matVec E w v = 1) →
          (∀ v : V, |w v - 1|
            ≤ ε₁ * (∑ j ∈ range t, M ^ j)
              + Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η))
          ∧ (ε₁ * (∑ j ∈ range t, M ^ j)
              + Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η) < 1 →
            ∀ v : V, 0 < w v) := by
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x v => x v + matVec E x v
      map_add' := fun x y => by
        ext v
        change (x v + y v) + matVec E (fun u => x u + y u) v
          = (x v + matVec E x v) + (y v + matVec E y v)
        rw [matVec_add]
        ring
      map_smul' := fun c x => by
        ext v
        change c * x v + matVec E (fun u => c * x u) v = c * (x v + matVec E x v)
        rw [matVec_smul]
        ring }
  have hη2_lt : η ^ 2 < 1 := by nlinarith
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hEx : ∀ v : V, matVec E x v = -x v := fun v => by
      have hv := congr_fun hx v
      change x v + matVec E x v = 0 at hv
      linarith
    have hl2 : l2Sq x = l2Sq (matVec E x) := by
      unfold l2Sq
      refine Finset.sum_congr rfl fun v _ => by rw [hEx v, neg_sq]
    have hle := hOp2 x
    rw [← hl2] at hle
    have hl2_zero : l2Sq x = 0 := by nlinarith [l2Sq_nonneg x]
    ext v
    have hsq_le : (x v) ^ 2 ≤ l2Sq x :=
      Finset.single_le_sum (f := fun u => (x u) ^ 2) (fun u _ => sq_nonneg _) (Finset.mem_univ v)
    have hsq_zero : (x v) ^ 2 = 0 := le_antisymm (hsq_le.trans hl2_zero.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_zero
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  have hex_uniq : ∃! w : V → ℝ, ∀ v : V, w v + matVec E w v = 1 := by
    obtain ⟨w, hw⟩ := hL_surj (fun _ => 1)
    refine ⟨w, fun v => congr_fun hw v, fun w' hw' => ?_⟩
    exact hL_inj (funext fun v => (hw' v).trans (congr_fun hw v).symm)
  refine ⟨hex_uniq, fun w hw => ?_⟩
  let δ : V → ℝ := fun u => w u - 1
  have hδ_eq : ∀ v : V, δ v = -matVec E (fun _ => 1) v + (-matVec E δ v) := by
    intro v
    have hlin : matVec E w v = matVec E (fun _ => 1) v + matVec E δ v := by
      have hdecomp : w = fun z => (1 : ℝ) + δ z := by ext z; dsimp [δ]; ring
      conv_lhs => rw [hdecomp]
      exact matVec_add E (fun _ => 1) δ v
    dsimp [δ]
    linarith [hw v]
  have hE1_l2 : Real.sqrt (l2Sq (matVec E (fun _ => 1))) ≤ Real.sqrt (Fintype.card V : ℝ) * ε₁ := by
    have h1 : l2Sq (matVec E (fun _ => 1)) ≤ (Fintype.card V : ℝ) * ε₁ ^ 2 := by
      unfold l2Sq
      calc
        ∑ v : V, (matVec E (fun _ => 1) v) ^ 2
            ≤ ∑ _v : V, ε₁ ^ 2 := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (matVec E (fun _ => 1) v)]) (hE1 v)
        _ = (Fintype.card V : ℝ) * ε₁ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      Real.sqrt (l2Sq (matVec E (fun _ => 1)))
          ≤ Real.sqrt ((Fintype.card V : ℝ) * ε₁ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (ε₁ ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt (Fintype.card V : ℝ) * ε₁ := by rw [Real.sqrt_sq hε₁]
  have hδ_l2 : Real.sqrt (l2Sq δ) ≤ Real.sqrt (Fintype.card V : ℝ) * ε₁ / (1 - η) := by
    have htri := sqrt_l2Sq_add_le (fun v => -matVec E (fun _ => 1) v) (fun v => -matVec E δ v)
    have hδ_fun : (fun v => -matVec E (fun _ => 1) v + -matVec E δ v) = δ :=
      funext fun v => (hδ_eq v).symm
    rw [hδ_fun] at htri
    have hneg1 : l2Sq (fun v => -matVec E (fun _ => 1) v) = l2Sq (matVec E (fun _ => 1)) := by
      unfold l2Sq; refine Finset.sum_congr rfl fun v _ => neg_sq _
    have hneg2 : l2Sq (fun v => -matVec E δ v) = l2Sq (matVec E δ) := by
      unfold l2Sq; refine Finset.sum_congr rfl fun v _ => neg_sq _
    rw [hneg1, hneg2] at htri
    have hEδ : Real.sqrt (l2Sq (matVec E δ)) ≤ η * Real.sqrt (l2Sq δ) := by
      calc
        Real.sqrt (l2Sq (matVec E δ))
            ≤ Real.sqrt (η ^ 2 * l2Sq δ) := Real.sqrt_le_sqrt (hOp2 δ)
        _ = Real.sqrt (η ^ 2) * Real.sqrt (l2Sq δ) := Real.sqrt_mul (sq_nonneg η) _
        _ = η * Real.sqrt (l2Sq δ) := by rw [Real.sqrt_sq hη0]
    have h1m : (1 - η) * Real.sqrt (l2Sq δ) ≤ Real.sqrt (Fintype.card V : ℝ) * ε₁ := by
      linarith
    exact (le_div_iff₀ (by linarith : 0 < 1 - η)).2 (by linarith)
  have hbound : ∀ v : V,
      |w v - 1| ≤ ε₁ * (∑ j ∈ range t, M ^ j)
        + Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η) := by
    intro v
    rw [neumann_truncated_identity E w hw t v]
    have htri := abs_add_le
      (∑ j ∈ range t, (-1 : ℝ) ^ (j + 1) * matPowVec E j (matVec E (fun _ => 1)) v)
      ((-1 : ℝ) ^ t * matPowVec E t δ v)
    have hhead :
        |∑ j ∈ range t, (-1 : ℝ) ^ (j + 1) * matPowVec E j (matVec E (fun _ => 1)) v|
          ≤ ε₁ * (∑ j ∈ range t, M ^ j) := by
      calc
        |∑ j ∈ range t, (-1 : ℝ) ^ (j + 1) * matPowVec E j (matVec E (fun _ => 1)) v|
            ≤ ∑ j ∈ range t, |(-1 : ℝ) ^ (j + 1) * matPowVec E j (matVec E (fun _ => 1)) v| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ range t, |matPowVec E j (matVec E (fun _ => 1)) v| := by
              refine Finset.sum_congr rfl fun j _ => by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ j ∈ range t, M ^ j * ε₁ :=
              Finset.sum_le_sum fun j _ => matPowVec_linf_le E M hM hOpInf j _ ε₁ hε₁ hE1 v
        _ = ε₁ * ∑ j ∈ range t, M ^ j := by rw [← Finset.sum_mul, mul_comm]
    have htail :
        |(-1 : ℝ) ^ t * matPowVec E t δ v|
          ≤ Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hcoord : |matPowVec E t δ v| ≤ Real.sqrt (l2Sq (matPowVec E t δ)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun u => (matPowVec E t δ u) ^ 2)
            (fun u _ => sq_nonneg _) (Finset.mem_univ v))
      have hpow : Real.sqrt (l2Sq (matPowVec E t δ)) ≤ η ^ t * Real.sqrt (l2Sq δ) := by
        calc
          Real.sqrt (l2Sq (matPowVec E t δ))
              ≤ Real.sqrt ((η ^ 2) ^ t * l2Sq δ) :=
                Real.sqrt_le_sqrt (l2Sq_matPowVec_le E η hOp2 t δ)
          _ = Real.sqrt ((η ^ t) ^ 2 * l2Sq δ) := by rw [← pow_mul, mul_comm 2 t, pow_mul]
          _ = Real.sqrt ((η ^ t) ^ 2) * Real.sqrt (l2Sq δ) :=
                Real.sqrt_mul (sq_nonneg _) _
          _ = η ^ t * Real.sqrt (l2Sq δ) := by rw [Real.sqrt_sq (pow_nonneg hη0 t)]
      calc
        |matPowVec E t δ v|
            ≤ η ^ t * Real.sqrt (l2Sq δ) := hcoord.trans hpow
        _ ≤ η ^ t * (Real.sqrt (Fintype.card V : ℝ) * ε₁ / (1 - η)) :=
              mul_le_mul_of_nonneg_left hδ_l2 (pow_nonneg hη0 t)
        _ = Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η) := by ring
    exact htri.trans (add_le_add hhead htail)
  refine ⟨hbound, fun hlt v => ?_⟩
  have hv := hbound v
  have h1 := (abs_le.mp hv).1
  linarith

/-! ### Theorem 8: Sherman–Morrison Rank-1 Update & Positive Primal Certificate (Section 6) -/

theorem sherman_morrison_rank_one_update {V : Type*} [Fintype V]
    (E : V → V → ℝ) (c : ℝ) (hc : 0 ≤ c) (w : V → ℝ)
    (hw : ∀ v : V, w v + matVec E w v = 1) (hw_pos : ∀ v : V, 0 < w v) :
    let denom : ℝ := 1 + c * ∑ u : V, w u
    let y : V → ℝ := fun v => w v / denom
    0 < denom
      ∧ (∀ v : V, 0 < y v)
      ∧ (∀ v : V, y v + matVec E y v + c * ∑ u : V, y u = 1) := by
  intro denom y
  have hsum_nn : 0 ≤ ∑ u : V, w u := Finset.sum_nonneg fun u _ => (hw_pos u).le
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    nlinarith
  refine ⟨hdenom_pos, fun v => div_pos (hw_pos v) hdenom_pos, fun v => ?_⟩
  have hEy : matVec E y v = matVec E w v / denom := by
    unfold matVec
    dsimp only [y]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hsum_y : ∑ u : V, y u = (∑ u : V, w u) / denom := by
    dsimp only [y]
    rw [Finset.sum_div]
  rw [hEy, hsum_y]
  dsimp only [y, denom]
  have hne : 1 + c * ∑ u : V, w u ≠ 0 := hdenom_pos.ne'
  have hwv := hw v
  field_simp [hne]
  linarith

theorem sherman_morrison_primal_certificate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Finset (Finset V)) (dbar : ℝ) (hdbar : 0 < dbar) (k : ℕ) (hk : 2 ≤ k)
    (hunif : ∀ B ∈ H, B.card = k) (w : V → ℝ)
    (hw : ∀ v : V, w v + matVec (pertMat H dbar k) w v = 1)
    (hw_pos : ∀ v : V, 0 < w v) :
    let c : ℝ := ((k : ℝ) - 1) / (Fintype.card V : ℝ)
    let denom : ℝ := 1 + c * ∑ u : V, w u
    let x : V → ℝ := fun v => w v / (dbar * denom)
    let u : Finset V → ℝ := fun B => if B ∈ H then ∑ v ∈ B, x v else 0
    (∀ v : V, 0 < x v)
      ∧ (∀ B ∈ H, 0 < u B)
      ∧ (∀ B : Finset V, 0 ≤ u B)
      ∧ (∀ v : V, ∑ B ∈ H.filter (fun B => v ∈ B), u B = 1)
      ∧ (∑ B ∈ H, u B = (Fintype.card V : ℝ) / (k : ℝ)) := by
  intro c denom x u
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    have h1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact div_nonneg h1 (Nat.cast_nonneg _)
  obtain ⟨hdenom_pos, hy_pos, hy_eq⟩ :=
    sherman_morrison_rank_one_update (pertMat H dbar k) c hc_nn w hw hw_pos
  have hx_pos : ∀ v : V, 0 < x v := fun v =>
    div_pos (hw_pos v) (mul_pos hdbar hdenom_pos)
  have hu_pos : ∀ B ∈ H, 0 < u B := by
    intro B hBH
    dsimp only [u]
    simp only [hBH, ↓reduceIte]
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hunif B hBH]; omega)
    exact Finset.sum_pos (fun v _ => hx_pos v) hB_ne
  have hu_nn : ∀ B : Finset V, 0 ≤ u B := by
    intro B
    by_cases hBH : B ∈ H
    · exact (hu_pos B hBH).le
    · dsimp only [u]; simp [hBH]
  have hcov : ∀ v : V, ∑ B ∈ H.filter (fun B => v ∈ B), u B = 1 := by
    intro v
    have hgram_x : ∑ B ∈ H.filter (fun B => v ∈ B), u B = matVec (gramMat H) x v := by
      unfold matVec gramMat
      calc
        ∑ B ∈ H.filter (fun B => v ∈ B), u B
            = ∑ B ∈ H.filter (fun B => v ∈ B), ∑ z ∈ B, x z := by
              refine Finset.sum_congr rfl fun B hB => ?_
              have hBH := (Finset.mem_filter.mp hB).1
              dsimp only [u]; simp [hBH]
        _ = ∑ B ∈ H, (if v ∈ B then (1 : ℝ) else 0) * ∑ z : V, (if z ∈ B then (1 : ℝ) else 0) * x z := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun B _ => ?_
              by_cases hvB : v ∈ B
              · simp only [hvB, ↓reduceIte, one_mul]
                have hinner : ∑ z : V, (if z ∈ B then (1 : ℝ) else 0) * x z
                    = ∑ z : V, if z ∈ B then x z else 0 := by
                  refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
                rw [hinner, ← Finset.sum_filter]
                congr 1; ext z; simp
              · simp [hvB]
        _ = ∑ B ∈ H, ∑ z : V, ((if v ∈ B then (1 : ℝ) else 0) * (if z ∈ B then (1 : ℝ) else 0)) * x z := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ z : V, (∑ B ∈ H, (if v ∈ B then (1 : ℝ) else 0) * (if z ∈ B then (1 : ℝ) else 0)) * x z := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    rw [hgram_x]
    have hrel :
        matVec (gramMat H) x v
          = (w v / denom) + matVec (pertMat H dbar k) (fun z => w z / denom) v
            + c * ∑ z : V, (w z / denom) := by
      unfold matVec pertMat
      have h1 : ∀ z : V,
          (gramMat H v z / dbar - (if v = z then (1 : ℝ) else 0) - c) * (w z / denom)
            = gramMat H v z * x z
              - (if v = z then (w z / denom) else 0)
              - c * (w z / denom) := by
        intro z
        dsimp only [x]
        by_cases hvz : v = z
        · subst hvz; simp only [↓reduceIte]; field_simp [hdbar.ne', hdenom_pos.ne']
        · simp only [hvz, ↓reduceIte]; field_simp [hdbar.ne', hdenom_pos.ne']; ring
      have hsum := Finset.sum_congr rfl (fun z (_ : z ∈ univ) => h1 z)
      rw [hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiag : ∑ z : V, (if v = z then w z / denom else 0) = w v / denom := by simp
      rw [hdiag]
      ring
    rw [hrel]
    exact hy_eq v
  have htot : ∑ B ∈ H, u B = (Fintype.card V : ℝ) / (k : ℝ) := by
    have hdouble : (k : ℝ) * ∑ B ∈ H, u B = (Fintype.card V : ℝ) := by
      calc
        (k : ℝ) * ∑ B ∈ H, u B
            = ∑ B ∈ H, (B.card : ℝ) * u B := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun B hB => by rw [hunif B hB]
        _ = ∑ B ∈ H, ∑ _v ∈ B, u B := by
              refine Finset.sum_congr rfl fun B _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ B ∈ H, ∑ v : V, if v ∈ B then u B else 0 := by
              refine Finset.sum_congr rfl fun B _ => ?_
              have hfilt : univ.filter (fun v : V => v ∈ B) = B := by ext v; simp
              rw [← Finset.sum_filter (s := univ) (p := fun v : V => v ∈ B) (f := fun _ => u B),
                hfilt]
        _ = ∑ v : V, ∑ B ∈ H, if v ∈ B then u B else 0 := Finset.sum_comm
        _ = ∑ v : V, ∑ B ∈ H.filter (fun B => v ∈ B), u B := by
              refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
        _ = ∑ _v : V, (1 : ℝ) := Finset.sum_congr rfl fun v _ => hcov v
        _ = (Fintype.card V : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (eq_div_iff hk_pos.ne').2 (by linarith)
  exact ⟨hx_pos, hu_pos, hu_nn, hcov, htot⟩

/-- End-to-end deterministic primal feasibility certificate combining `neumann_truncated_linf_certificate`
and `sherman_morrison_primal_certificate`: if `E = pertMat H dbar k` satisfies the finite spectral,
row-sum, and residual bounds of Section 6, then `H` admits a strictly positive exact
unit-covering weight vector `u` of total mass `|V| / k`. -/
theorem end_to_end_neumann_sherman_morrison_certificate
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Finset (Finset V)) (dbar : ℝ) (hdbar : 0 < dbar) (k : ℕ) (hk : 2 ≤ k)
    (hunif : ∀ B ∈ H, B.card = k)
    (η M ε₁ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁)
    (hOp2 : ∀ x : V → ℝ, l2Sq (matVec (pertMat H dbar k) x) ≤ η ^ 2 * l2Sq x)
    (hOpInf : ∀ v : V, ∑ u : V, |pertMat H dbar k v u| ≤ M)
    (hE1 : ∀ v : V, |matVec (pertMat H dbar k) (fun _ => 1) v| ≤ ε₁)
    (t : ℕ)
    (hcert : ε₁ * (∑ j ∈ range t, M ^ j)
      + Real.sqrt (Fintype.card V : ℝ) * η ^ t * ε₁ / (1 - η) < 1) :
    ∃ u : Finset V → ℝ,
      (∀ B ∈ H, 0 < u B)
        ∧ (∀ B : Finset V, 0 ≤ u B)
        ∧ (∀ B : Finset V, B ∉ H → u B = 0)
        ∧ (∀ v : V, ∑ B ∈ H.filter (fun B => v ∈ B), u B = 1)
        ∧ (∑ B ∈ H, u B = (Fintype.card V : ℝ) / (k : ℝ)) := by
  obtain ⟨⟨w, hw, _⟩, hrest⟩ :=
    neumann_truncated_linf_certificate (pertMat H dbar k) η M ε₁ hη0 hη1 hM hε₁ hOp2 hOpInf hE1 t
  have hw_pos : ∀ v : V, 0 < w v := (hrest w hw).2 hcert
  obtain ⟨_, hu_pos, hu_nn, hcov, htot⟩ :=
    sherman_morrison_primal_certificate H dbar hdbar k hk hunif w hw hw_pos
  let c : ℝ := ((k : ℝ) - 1) / (Fintype.card V : ℝ)
  let denom : ℝ := 1 + c * ∑ z : V, w z
  let x : V → ℝ := fun v => w v / (dbar * denom)
  refine ⟨fun B => if B ∈ H then ∑ v ∈ B, x v else 0, hu_pos, hu_nn, ?_, hcov, htot⟩
  intro B hBH
  simp [hBH]

end ChifExact

end
