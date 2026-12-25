module

public import NHBandPoisson.CrossoverDefectLinearTilt
public import NHBandPoisson.CrossoverGaussianWeightedVolume

/-! A fixed Gaussian moment for the nonlinear action can be combined
with the real-linear determinant envelope on the same precision. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem lintegral_crossoverGaussianLinear_and_test_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {W a B : ℝ} (hW : 0 < W) (ha : 0 < a)
    (hLower : ∀ x : I → ℝ, a * (∑ i, (x i)^2) ≤ x ⬝ᵥ A *ᵥ x)
    (hB : 4*B ≤ Real.sqrt W) (hWidth : 2 ≤ a*Real.sqrt W)
    (G : EuclideanSpace ℝ I → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) ((2*W)⁻¹ • A⁻¹)
    (∫⁻ z, G z ^ 2 ∂μ) ≤ C →
    (∫⁻ x : I → ℝ, G (toLp 2 x) * ENNReal.ofReal
      (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ i, (B*|x i|+B*(x i)^2)))) ≤
      ENNReal.ofReal (Real.exp (((2*B)^2/2+a⁻¹)*(Fintype.card I:ℝ)/(2*Real.sqrt W))) *
        C^(1/2:ℝ) *
        ∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x))) := by
  intro μ hG₂
  let f (x : I → ℝ) := ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)))
  let Z := ∫⁻ x, f x
  let l (z : EuclideanSpace ℝ I) := ENNReal.ofReal
    (Real.exp (∑ i, (B*|z i|+B*(z i)^2)))
  let T := ((2*B)^2/2+a⁻¹)*(Fintype.card I:ℝ)/Real.sqrt W
  have hl : Measurable l := by
    unfold l
    fun_prop
  have hZ : Z = ENNReal.ofReal ((Real.sqrt A.det)⁻¹ * (Real.sqrt (2*Real.pi/(2*W)))^Fintype.card I) := by
    rw [← lintegral_exp_neg_gaussianQuadratic hA (W := 2*W) (by positivity)]
    apply lintegral_congr
    intro x
    unfold f
    congr 2
    ring
  have hZ₀ : Z ≠ 0 := by rw [hZ]; exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity [hA.det_pos])
  have hZ₁ : Z ≠ ⊤ := hZ.trans_ne ENNReal.ofReal_ne_top
  have hL₂ : (∫⁻ z, l z^2 ∂μ) ≤ ENNReal.ofReal (Real.exp T) := by
    have hWeight := lintegral_crossoverGaussianQuadratic_weighted hA hW (fun z ↦ l z^2) (hl.pow_const 2)
    have hPoint (x : I → ℝ) :
        l (toLp 2 x)^2 * f x = ENNReal.ofReal
          (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ i, ((2*B)*|x i|+(2*B)*(x i)^2))) := by
      unfold l f
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      push_cast
      rw [Finset.mul_sum]
      have hSum (i : I) :
          (2:ℝ)*(B*|x i|+B*(x i)^2) = (2*B)*|x i|+(2*B)*(x i)^2 := by ring
      simp_rw [hSum]
      ring
    have h := lintegral_crossoverGaussian_linearTilt_le hA hW ha hLower
      (B := 2*B) (by linarith only [hB]) hWidth
    rw [← lintegral_congr hPoint, hWeight] at h
    change (∫⁻ z, l z^2 ∂μ) * Z ≤ ENNReal.ofReal (Real.exp T)*Z at h
    have hh := mul_le_mul' (a := Z⁻¹) le_rfl h
    have hCancel (u : ℝ≥0∞) : Z⁻¹ * (u * Z) = u := by
      rw [mul_left_comm Z⁻¹ u Z, ENNReal.inv_mul_cancel hZ₀ hZ₁, mul_one]
    simpa only [hCancel] using hh
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hl.aemeasurable hG.aemeasurable
  simp only [show (2:ℝ)=(2:ℕ) by norm_num, ENNReal.rpow_natCast, Pi.mul_apply] at hCS
  norm_num only [Nat.cast_ofNat] at hCS
  have hCS' : (∫⁻ z, l z * G z ∂μ) ≤ ENNReal.ofReal (Real.exp (T/2)) * C^(1/2:ℝ) := by
    have h := hCS.trans (mul_le_mul'
      (ENNReal.rpow_le_rpow hL₂ (by norm_num : (0:ℝ) ≤ (1/2:ℝ)))
      (ENNReal.rpow_le_rpow hG₂ (by norm_num : (0:ℝ) ≤ (1/2:ℝ))))
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
      ← Real.exp_mul] at h
    simpa only [one_div, div_eq_mul_inv, one_mul] using h
  have hFact (x : I → ℝ) :
      G (toLp 2 x) * ENNReal.ofReal
        (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ i, (B*|x i|+B*(x i)^2))) =
          (l (toLp 2 x) * G (toLp 2 x)) * f x := by
    have hExp : ENNReal.ofReal
        (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ i, (B*|x i|+B*(x i)^2))) = f x*l (toLp 2 x) := by
      unfold f l
      rw [WithLp.ofLp_toLp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hExp, mul_comm (f x), ← mul_assoc, mul_comm (G (toLp 2 x))]
  refine (lintegral_congr hFact).trans_le ?_
  rw [lintegral_crossoverGaussianQuadratic_weighted hA hW (fun z ↦ l z*G z) (hl.mul hG)]
  have hT : T/2 = ((2*B)^2/2+a⁻¹)*(Fintype.card I:ℝ)/(2*Real.sqrt W) := by
    unfold T
    ring
  simpa only [hT] using mul_le_mul' hCS' (le_rfl : Z ≤ Z)

end NHBandPoisson
