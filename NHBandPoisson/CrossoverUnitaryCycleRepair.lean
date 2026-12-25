module

public import NHBandPoisson.GinibreClosedHeightReadout
public import NHBandPoisson.GinibreCyclicAngularTransfer
public import NHBandPoisson.GinibreRingAugmentedRadialChart
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! A closed angular path can be repaired after replacing its exceptional
increments by distributing the unitary closure correction over all steps. -/

@[expose] public noncomputable section

open Matrix Complex NormedSpace selfAdjoint Unitary
open scoped Matrix.Norms.L2Operator Real

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

private theorem crossover_expUnitary_argSelfAdjoint (u : U) : expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext
  have : ContinuousOn arg (spectrum ℂ (u : M)) := (Matrix.finite_spectrum (u : M)).continuousOn arg
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : M)]
  congr! 1 with y hy
  have hNorm : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have hLog : I * y.arg = log y := Complex.ext (by simp [log_re, hNorm]) (by simp [log_im])
  simpa [← exp_eq_exp_ℂ, hLog] using exp_log (norm_ne_zero_iff.mp (hNorm ▸ one_ne_zero))

set_option maxHeartbeats 2500000 in
theorem exists_crossoverUnitary_root_near_one (u : U) {n : ℕ} (hn : 0 < n) :
    ∃ v : U, v ^ n = u ∧ ‖v.val - (1 : M)‖ ≤ Real.pi / n := by
  let H := argSelfAdjoint u
  let q : ℝ := (n : ℝ)⁻¹
  let v := expUnitary (q • H)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 ≤ q := inv_nonneg.mpr hnr.le
  have hH : ‖H‖ ≤ Real.pi := norm_argSelfAdjoint_le_pi u
  have hBound : ‖q • H‖ ≤ Real.pi / n := by
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left hH hq).trans_eq (by unfold q; rw [div_eq_inv_mul])
  refine ⟨v, ?_, ?_⟩
  · apply Subtype.ext
    change (NormedSpace.exp (Complex.I • (q • (H : M)))) ^ n = u.val
    rw [← Matrix.exp_nsmul]
    have hArg : n • (Complex.I • (q • (H : M))) = Complex.I • (H : M) := by
      rw [smul_comm n Complex.I, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        show (n : ℝ) * q = 1 from mul_inv_cancel₀ hnr.ne', one_smul]
    rw [hArg, ← selfAdjoint.expUnitary_coe, crossover_expUnitary_argSelfAdjoint]
  · have hSmall : ‖q • H‖ ≤ Real.pi := hBound.trans
      (div_le_self Real.pi_pos.le (by exact_mod_cast Nat.succ_le_of_lt hn))
    have hSq := selfAdjoint.norm_sq_expUnitary_sub_one hSmall
    have hNorm : ‖v.val - (1 : M)‖ ≤ ‖q • H‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖(expUnitary (q • H) - 1 : M)‖ ^ 2 ≤ _
      rw [hSq]
      nlinarith only [Real.one_sub_sq_div_two_le_cos (x := ‖q • H‖)]
    exact hNorm.trans hBound

set_option maxHeartbeats 2300000 in
theorem exists_crossoverUnitary_closed_increments_near {l : ℕ} (x : Fin (l + 1) → U) :
    ∃ y : Fin (l + 1) → U, ginibreOrderedFinProduct y = 1 ∧
      ∀ i, ‖(y i).val - (x i).val‖ ≤ Real.pi / (l + 1 : ℝ) := by
  let N := l + 1
  let e (m : ℕ) : Fin N := ⟨m % N, Nat.mod_lt _ (Nat.succ_pos l)⟩
  let a (m : ℕ) := x (e m)
  let p := ginibreOrderedProduct a
  obtain ⟨C, hC, hNear⟩ := exists_crossoverUnitary_root_near_one (p N)⁻¹ (Nat.succ_pos l)
  let z (m : ℕ) := (p m)⁻¹ * C * p m * a m
  let y (i : Fin N) := z i.val
  have hPrefix (m : ℕ) : ginibreOrderedProduct z m = C ^ m * p m := by
    induction m with
    | zero => simp [ginibreOrderedProduct, p]
    | succ m hm =>
      rw [ginibreOrderedProduct_succ, hm, pow_succ]
      unfold z
      rw [show p (m + 1) = p m * a m from ginibreOrderedProduct_succ a m]
      group
  refine ⟨y, ?_, ?_⟩
  · change ginibreOrderedProduct z N = 1
    rw [hPrefix, hC, inv_mul_cancel]
  · intro i
    have hi : e i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    let P := p i.val
    have hEq : (y i).val - (x i).val = (P⁻¹).val * (C.val - 1) * P.val * (x i).val := by
      have hP : (P⁻¹).val * P.val = 1 := Unitary.star_mul_self_of_mem P.property
      change (P⁻¹).val * C.val * P.val * (a i.val).val - (x i).val = _
      rw [show a i.val = x i from congrArg x hi, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        Matrix.sub_mul, hP, Matrix.one_mul]
    rw [hEq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    simpa only [Nat.cast_succ, N] using hNear

set_option maxHeartbeats 2100000 in
theorem exists_crossoverUnitary_cycle_with_repaired_relative_edges {l : ℕ}
    (Y : Fin (l + 1) → U) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Z : Fin (l + 1) → U,
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Z i j - (1 : M)‖ ≤ r + Real.pi / (l + 1 : ℝ)) ∧
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Y i j - (1 : M)‖ ≤ r →
        ‖ginibreRingRelativeUnitary Z i j - ginibreRingRelativeUnitary Y i j‖ ≤ Real.pi / (l + 1 : ℝ)) := by
  let next := finRotate (l + 1)
  let x (i : Fin (l + 1)) := Y i * (Y (next i))⁻¹
  let a (i : Fin (l + 1)) := if ‖(x i).val - (1 : M)‖ ≤ r then x i else 1
  obtain ⟨y, hy, hNear⟩ := exists_crossoverUnitary_closed_increments_near a
  let P (i : Fin (l + 1)) := ginibreClosedHeightReadout (1 : U) y i
  let Z (i : Fin (l + 1)) := (P i)⁻¹
  have hRel (i : Fin (l + 1)) : ginibreRingRelativeUnitary Z i (next i) = (y i).val := by
    have h := ginibreClosedHeightReadout_rotate (1 : U) y hy i
    change P (next i) = P i * y i at h
    change ((P i)⁻¹ * ((P (next i))⁻¹)⁻¹ : U).val = _
    rw [inv_inv, h, inv_mul_cancel_left]
  have hDist (i : Fin (l + 1)) : ‖(a i).val - (1 : M)‖ ≤ r := by
    unfold a
    split_ifs with h
    · exact h
    · change ‖(1 : M) - 1‖ ≤ r
      simpa only [sub_self, norm_zero] using hr
  have hFwd (i : Fin (l + 1)) : ‖ginibreRingRelativeUnitary Z i (next i) - (1 : M)‖ ≤ r + Real.pi / (l + 1 : ℝ) := by
    rw [hRel, show (y i).val - (1 : M) = ((y i).val - (a i).val) + ((a i).val - 1) by abel]
    exact ((norm_add_le _ _).trans (add_le_add (hNear i) (hDist i))).trans_eq (add_comm _ _)
  have hClose (i : Fin (l + 1)) (hi : ‖ginibreRingRelativeUnitary Y i (next i) - (1 : M)‖ ≤ r) :
      ‖ginibreRingRelativeUnitary Z i (next i) - ginibreRingRelativeUnitary Y i (next i)‖ ≤ Real.pi / (l + 1 : ℝ) := by
    rw [hRel]
    have h : a i = x i := ite_eq_left hi
    have hComparison := hNear i
    rw [h] at hComparison
    exact hComparison
  have hAdj (V : Fin (l + 1) → U) (i j : Fin (l + 1)) :
      (ginibreRingRelativeUnitary V i j)ᴴ = ginibreRingRelativeUnitary V j i := by
    simp only [ginibreRingRelativeUnitary, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hInv (V : Fin (l + 1) → U) (i j : Fin (l + 1)) :
      ‖ginibreRingRelativeUnitary V i j - (1 : M)‖ = ‖ginibreRingRelativeUnitary V j i - (1 : M)‖ := by
    calc
      _ = ‖(ginibreRingRelativeUnitary V i j - (1 : M))ᴴ‖ := (Matrix.l2_opNorm_conjTranspose _).symm
      _ = _ := by rw [Matrix.conjTranspose_sub, hAdj, Matrix.conjTranspose_one]
  refine ⟨Z, ?_, ?_⟩
  · intro i j h
    rcases ginibre_cyclicBlockDistance_le_one_cases i j h with he | he | he
    · subst j
      simp only [ginibreRingRelativeUnitary_self, sub_self, norm_zero]; positivity
    · subst j; exact hFwd i
    · rw [hInv Z i j, show i = next j by rw [he, Equiv.apply_symm_apply]]
      exact hFwd j
  · intro i j h hY
    rcases ginibre_cyclicBlockDistance_le_one_cases i j h with he | he | he
    · subst j
      simp only [ginibreRingRelativeUnitary_self, sub_self, norm_zero]; positivity
    · subst j; exact hClose i hY
    · have hnext : i = next j := by rw [he, Equiv.apply_symm_apply]
      rw [← hAdj Z j i, ← hAdj Y j i, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose, hnext]
      exact hClose j (by rw [← hnext, ← hInv Y i j]; exact hY)

end NHBandPoisson
