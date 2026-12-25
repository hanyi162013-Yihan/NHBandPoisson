module

public import NHBandPoisson.CrossoverConeCholeskyQuadraticExpansion
public import NHBandPoisson.CrossoverConeIsotropicGaussianStep

/-! A Gram displacement of order s plus order s squared yields
explicit first and second factor coefficients with a cubic remainder. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 2500000 in
theorem norm_crossoverCholeskyLowerFactor_sub_scaled_quadratic_le {k : ℕ} (A H K : M[k+1])
    (s : ℝ) (hs : 0 ≤ s) (hA : A.IsLowerTriangular) (hD : ∀ i, star (A i i)=A i i)
    (hNear : ‖A-1‖ ≤ 1/(2*((k+1:ℕ):ℝ)))
    (hGram : A*Aᴴ-1 = s • H+s^2 • K) :
    let n : ℝ := ((k+1:ℕ):ℝ)
    let T := crossoverCholeskyTangentFromHermitian (k+1)
    let U := T H
    let B := T K
    let W := U+s • B
    ‖A-1-(s • U+s^2 • (B-T (U*Uᴴ)))‖ ≤
      s^3*(12*n^2*‖H+s • K‖^3+n*(‖W‖+‖U‖)*‖B‖) := by
  intro n T U B W
  let Δ := A*Aᴴ-1
  let V := T Δ
  let R := V-T (V*Vᴴ)
  let S := s • U+s^2 • (B-T (U*Uᴴ))
  have hΔ : Δ=s • (H+s • K) := by
    change A*Aᴴ-1 = _
    rw [hGram]
    module
  have hTJ (X Y : M[k+1]) : T (X+Y)=T X+T Y := crossoverCholeskyTangentFromHermitian_add X Y
  have hTS (a : ℝ) (X : M[k+1]) : T (a • X) = a • T X :=
    crossoverCholeskyTangentFromHermitian_smul a X
  have hV : V = s • W := by
    change T Δ = _
    rw [hΔ,hTS,hTJ,hTS]
  have hVV : (s • W)*(s • W)ᴴ = s^2 • (W*Wᴴ) := by
    rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  have hRS : R-S = s^2 • (T (U*Uᴴ)-T (W*Wᴴ)) := by
    change V-T (V*Vᴴ)-(s • U+s^2 • (B-T (U*Uᴴ))) = _
    rw [hV,hVV,hTS]
    unfold W
    module
  have hR : ‖A-1-R‖ ≤ (s^3)*(12*n^2*‖H+s • K‖^3) := by
    have h := norm_crossoverCholeskyLowerFactor_sub_quadratic_le A hA hD hNear
    change ‖A-1-R‖ ≤ 12*n^2*‖Δ‖^3 at h
    rw [hΔ,norm_smul,Real.norm_of_nonneg hs,mul_pow] at h
    exact h.trans_eq (by ring)
  have hDifference : ‖W*Wᴴ-U*Uᴴ‖ ≤ n*(‖W‖+‖U‖)*(s*‖B‖) := by
    have hSplit : W*Wᴴ-U*Uᴴ = (W-U)*Wᴴ+U*(W-U)ᴴ := by
      rw [Matrix.conjTranspose_sub W U]
      noncomm_ring
    have hW : ‖W-U‖=s*‖B‖ := by
      have h : W-U=s • B := by unfold W; abel
      rw [h,norm_smul,Real.norm_of_nonneg hs]
    rw [hSplit]
    apply (norm_add_le _ _).trans
    have h1 := norm_crossoverConeMatrix_mul_le_rank_mul (W-U) Wᴴ
    have h2 := norm_crossoverConeMatrix_mul_le_rank_mul U (W-U)ᴴ
    rw [Matrix.norm_conjTranspose,hW] at h1 h2
    exact (add_le_add h1 h2).trans_eq (by unfold n; ring)
  have hS : ‖R-S‖ ≤ s^3*(n*(‖W‖+‖U‖)*‖B‖) := by
    rw [hRS,norm_smul,Real.norm_of_nonneg (sq_nonneg s),
      ← show T (U*Uᴴ-W*Wᴴ) = T (U*Uᴴ)-T (W*Wᴴ) from crossoverCholeskyTangentFromHermitian_sub _ _]
    have h : ‖T (U*Uᴴ-W*Wᴴ)‖ ≤ n*(‖W‖+‖U‖)*(s*‖B‖) := by
      apply (norm_crossoverCholeskyTangentFromHermitian_le _).trans
      rw [← norm_neg (U*Uᴴ-W*Wᴴ),neg_sub]
      exact hDifference
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans_eq (by ring)
  change ‖A-1-S‖ ≤ _
  rw [show A-1-S=(A-1-R)+(R-S) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hR hS).trans_eq (by ring))

theorem crossoverConeIsotropicGaussianStep_eq_scaled {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (H : M[k]) (hH : H.IsHermitian) :
    crossoverConeIsotropicGaussianStep t H-1 =
      Real.sqrt t • H+(Real.sqrt t)^2 • ((1/4:ℝ) • (H*H)+((k:ℝ)/4) • (1:M[k])) := by
  rw [crossoverConeIsotropicGaussianStep_eq_quadratic ht H hH,Real.sq_sqrt ht]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
  push_cast
  ring

theorem norm_crossoverConeIsotropicGaussianFactor_sub_scaled_quadratic_le (k : ℕ)
    {t : ℝ} (ht : 0 < t) (H : M[k+1]) (hH : H.IsHermitian)
    (hNear : ‖crossoverConeIsotropicGaussianFactor k ht H-1‖ ≤ 1/(2*((k+1:ℕ):ℝ))) :
    let n : ℝ := ((k+1:ℕ):ℝ)
    let s := Real.sqrt t
    let K := ((1/4:ℝ) • (H*H)+((n:ℝ)/4) • (1:M[k+1]))
    let T := crossoverCholeskyTangentFromHermitian (k+1)
    let U := T H
    let B := T K
    let W := U+s • B
    ‖crossoverConeIsotropicGaussianFactor k ht H-1-
      (s • U+s^2 • (B-T (U*Uᴴ)))‖ ≤
      s^3*(12*n^2*‖H+s • K‖^3+n*(‖W‖+‖U‖)*‖B‖) := by
  intro n s K T U B W
  let P : CrossoverPositiveCone (k+1) :=
    ⟨crossoverConeIsotropicGaussianStep t H,posDef_crossoverConeIsotropicGaussianStep k H ht⟩
  let A := crossoverPositiveConeCholeskyFactor k P
  let p := (crossoverPositiveConeCholeskyChart k).symm P
  obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k p
  have hD' (i : Fin (k+1)) : star (A i i)=A i i := by
    change star ((crossoverCholeskyStateFromEndpoints k p).2 i i) = (crossoverCholeskyStateFromEndpoints k p).2 i i
    rw [hD i,Complex.star_def,Complex.conj_ofReal]
  have hG : A*Aᴴ-1=s • H+s^2 • K := by
    have h : A*Aᴴ=P.val := crossoverPositiveConeCholeskyFactor_gram k P
    rw [h]
    exact crossoverConeIsotropicGaussianStep_eq_scaled ht.le H hH
  exact norm_crossoverCholeskyLowerFactor_sub_scaled_quadratic_le A H K s (Real.sqrt_nonneg _) hL hD' hNear hG

end NHBandPoisson
