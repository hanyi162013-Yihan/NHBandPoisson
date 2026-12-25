module

public import NHBandPoisson.ResolventRestrictionMoment

/-! A polynomial bound on the size of a cut preserves exponential decay
of the resolvent difference at a smaller fractional moment. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

theorem lintegral_inverseRestrictionDifference_decay {Ω I J : Type*}
    [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) (T : Ω → Matrix I I ℂ) (hTm : Measurable T) (e : J ↪ I)
    (x y : J) {q : ℝ} (hq : 0<q) (hq' : q≤1) (S : Finset (J × RestrictionExterior e))
    {W D : ℕ} (hW : 0<W) (hSize : S.card≤6*W^2) {P c : ℝ} (hP : 1≤P)
    (hDet : ∀ᵐ ω ∂μ, (T ω).det ≠ 0 ∧ ((T ω).submatrix e e).det ≠ 0)
    (hSupp : ∀ᵐ ω ∂μ, ∀ u : J, ∀ v : RestrictionExterior e, (u,v) ∉ S → T ω (e u) v.val=0)
    (hA : ∀ b ∈ S, (∫⁻ ω, scalarSquarePower q (((T ω).submatrix e e)⁻¹ x b.1) ∂μ) ≤
      ENNReal.ofReal (P*Real.exp (-c*D/W)))
    (hB : ∀ b ∈ S, (∫⁻ ω, scalarSquarePower q (T ω (e b.1) b.2.val) ∂μ) ≤ ENNReal.ofReal (2*(W:ℝ)))
    (hC : ∀ b ∈ S, (∫⁻ ω, scalarSquarePower q ((T ω)⁻¹ b.2.val (e y)) ∂μ) ≤ ENNReal.ofReal P) :
    (∫⁻ ω, scalarSquarePower (q/3) ((T ω)⁻¹ (e x) (e y)-((T ω).submatrix e e)⁻¹ x y) ∂μ) ≤
      ENNReal.ofReal (12*P^2*(W:ℝ)^3*Real.exp (-(c/3)*D/W)) := by
  classical
  let A := ENNReal.ofReal (P*Real.exp (-c*D/W))
  let B := ENNReal.ofReal (2*(W:ℝ))
  let C := ENNReal.ofReal P
  let E := Real.exp (-(c/3)*D/W)
  have hA' : A^(1/3 : ℝ)≤ENNReal.ofReal (P*E) := by
    unfold A E
    have hE : (-c*(D:ℝ)/W)*(1/3)= -(c/3)*D/W := by ring
    simpa only [hE] using ofReal_expEnvelope_rpow_le P (-c*(D:ℝ)/W) hP
      (by norm_num : (0:ℝ)≤1/3) (by norm_num)
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hP₀ : 0≤P := zero_le_one.trans hP
  have hB' : B^(1/3 : ℝ)≤B := by
    unfold B
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/3)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
  have hC' : C^(1/3 : ℝ)≤C := by
    unfold C
    rw [ENNReal.ofReal_rpow_of_nonneg hP₀ (by norm_num : (0:ℝ)≤1/3)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hP (by norm_num))
  have hS : (S.card : ℝ≥0∞)≤ENNReal.ofReal (6*(W:ℝ)^2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),ENNReal.ofReal_pow (by positivity) 2,
      ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
    exact_mod_cast hSize
  calc
    _ ≤ (S.card : ℝ≥0∞)*(A^(1/3 : ℝ)*B^(1/3 : ℝ)*C^(1/3 : ℝ)) :=
      lintegral_inverseRestrictionDifference_le μ T hTm e x y hq hq' S A B C hDet hSupp hA hB hC
    _ ≤ ENNReal.ofReal (6*(W:ℝ)^2)*(ENNReal.ofReal (P*E)*B*C) :=
      mul_le_mul' hS (mul_le_mul' (mul_le_mul' hA' hB') hC')
    _ = _ := by
      unfold B C
      rw [← ENNReal.ofReal_mul (mul_nonneg hP₀ (Real.exp_nonneg _)),
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end NHBandPoisson
