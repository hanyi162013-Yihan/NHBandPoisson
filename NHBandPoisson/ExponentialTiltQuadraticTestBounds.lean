module

public import NHBandPoisson.AdditionalExponentialTiltVariation

/-! Two-sided centered exponential moments give Cauchy–Schwarz
comparisons for all bounded measurable tests. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem abs_integral_sub_le_tvDist_of_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : μ ≪ ν)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ B * tvDist μ ν := by
  let d (x : X) := (μ.rnDeriv ν x).toReal
  have hV : Integrable f ν := integrable_of_measurable_abs_le hf hB
  have hM : Integrable f μ := integrable_of_measurable_abs_le hf hB
  have hDf : Integrable (fun x ↦ d x * f x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hAC).mpr hM
  have hD : Integrable d ν := by
    simpa only [mul_one] using (integrable_toReal_rnDeriv_mul_iff hAC).mpr (integrable_const (1 : ℝ))
  rw [← integral_toReal_rnDeriv_mul hAC, ← integral_sub hDf hV]
  refine abs_integral_le_integral_abs.trans ?_
  have he (x : X) : |d x * f x - f x| = |1 - d x| * |f x| := by
    rw [show d x * f x - f x = (d x - 1) * f x by ring, abs_mul, abs_sub_comm]
  have hI : Integrable (fun x ↦ |1 - d x|) ν := ((integrable_const _).sub hD).norm
  have h := integral_mono (hDf.sub hV).norm (hI.const_mul B) (fun x ↦ by
    change ‖d x * f x - f x‖ ≤ B * |1 - d x|
    rw [Real.norm_eq_abs, he, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))
  simp only [Real.norm_eq_abs, Pi.sub_apply] at h
  rw [integral_const_mul] at h
  exact h.trans_eq (by rw [tvDist_eq_integral_abs_rnDeriv_of_ac hAC])

private theorem memLp_two_exp_of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    MemLp (fun x ↦ Real.exp (f x)) 2 μ :=
  memLp_of_bounded (ae_of_all _ fun x ↦ ⟨(Real.exp_pos _).le,
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hM x))⟩) hf.exp.aestronglyMeasurable _

theorem abs_integral_tilted_comparison_of_centered_exp_secondMoments
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Measurable f) {M J : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hPos : (∫ x, Real.exp (2 * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ J)
    (hNeg : (∫ x, Real.exp ((-2) * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ J)
    {ψ : X → ℝ} (hψ : Measurable ψ) {B : ℝ} (_hB : 0 ≤ B) (hψB : ∀ x, |ψ x| ≤ B) :
    let R := μ.tilted f
    |∫ x, ψ x ∂R| ≤ Real.sqrt J * Real.sqrt (∫ x, ψ x ^ 2 ∂μ) ∧
      |∫ x, ψ x ∂μ| ≤ Real.sqrt J * Real.sqrt (∫ x, ψ x ^ 2 ∂R) := by
  intro R
  let m := ∫ y, f y ∂μ
  let F (x : X) := f x - m
  let e (x : X) := Real.exp (F x)
  let g (x : X) := Real.exp (-F x)
  let Z := ∫ x, e x ∂μ
  let d (x : X) := e x / Z
  let A (x : X) := Real.sqrt (d x) * ψ x
  let D (x : X) := Real.sqrt ((d x)⁻¹)
  have hF : Measurable F := hf.sub_const m
  have hFB (x : X) : |F x| ≤ M + |m| := (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
  have heLp : MemLp e 2 μ := memLp_two_exp_of_bounded hF hFB
  have hgLp : MemLp g 2 μ := memLp_two_exp_of_bounded hF.neg (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hFB x)
  have he₂ : (∫ x, e x ^ 2 ∂μ) ≤ J := by simpa only [e, ← Real.exp_nat_mul, Nat.cast_ofNat] using hPos
  have hg₂ : (∫ x, g x ^ 2 ∂μ) ≤ J := by
    simpa only [g, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg, neg_mul] using hNeg
  have hZ : 1 ≤ Z := one_le_integral_exp_centered_of_bounded μ hf hM
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hZup : Z ≤ Real.sqrt J := by
    have h := (integral_abs_le_sqrt_integral_sq heLp).trans (Real.sqrt_le_sqrt he₂)
    simpa only [e, abs_of_pos (Real.exp_pos _)] using h
  have hGup : (∫ x, g x ∂μ) ≤ Real.sqrt J := by
    have h := (integral_abs_le_sqrt_integral_sq hgLp).trans (Real.sqrt_le_sqrt hg₂)
    simpa only [g, abs_of_pos (Real.exp_pos _)] using h
  have hd (x : X) : 0 < d x := div_pos (Real.exp_pos _) hZp
  have hDM : Measurable d := hF.exp.div_const _
  have hDLp : MemLp d 2 μ := by
    have heq : Z⁻¹ • e = d := by
      funext x
      change Z⁻¹ * e x = e x / Z
      rw [div_eq_inv_mul]
    exact heq ▸ heLp.const_smul Z⁻¹
  have hDL₂ : (∫ x, d x ^ 2 ∂μ) ≤ J := by
    simp only [d, div_pow, integral_div]
    exact (div_le_self (integral_nonneg fun x ↦ sq_nonneg (e x)) (one_le_pow₀ hZ)).trans he₂
  have hψLp : MemLp ψ 2 μ := memLp_of_bounded
    (ae_of_all _ fun x ↦ abs_le.mp (hψB x)) hψ.aestronglyMeasurable _
  have hR : R = μ.tilted F := (tilt_sub_const_eq μ f m).symm
  constructor
  · rw [hR, integral_tilted]
    change |∫ x, d x * ψ x ∂μ| ≤ _
    refine abs_integral_le_integral_abs.trans ?_
    simp only [abs_mul, ← Real.norm_eq_abs]
    exact (integral_mul_norm_le_sqrt_integral_sq hDLp hψLp).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hDL₂) (Real.sqrt_nonneg _))
  have hAsq (x : X) : A x ^ 2 = d x * ψ x ^ 2 := by unfold A; rw [mul_pow, Real.sq_sqrt (hd x).le]
  have hDsq (x : X) : D x ^ 2 = Z * g x := by
    unfold D d e g
    rw [Real.sq_sqrt (inv_nonneg.mpr (hd x).le), inv_div, Real.exp_neg, div_eq_mul_inv]
  have hAm : Measurable A := (Real.continuous_sqrt.measurable.comp hDM).mul hψ
  have hDm : Measurable D := Real.continuous_sqrt.measurable.comp hDM.inv
  have hAI : MemLp A 2 μ := by
    apply (memLp_two_iff_integrable_sq hAm.aestronglyMeasurable).mpr
    simp_rw [hAsq]
    have hi : Integrable d μ := hDLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact hi.mul_bdd ((hψ.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hψB x) 2)
  have hDI : MemLp D 2 μ := by
    apply (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).mpr
    simp_rw [hDsq]
    exact (hgLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).const_mul Z
  have hAInt : (∫ x, A x ^ 2 ∂μ) = ∫ x, ψ x ^ 2 ∂R := by
    rw [hR, integral_tilted]
    simp only [hAsq, smul_eq_mul]
    rfl
  have hDInt : (∫ x, D x ^ 2 ∂μ) ≤ J := by
    simp_rw [hDsq, integral_const_mul]
    have hJ : 0 ≤ J := (integral_nonneg fun x ↦ sq_nonneg (e x)).trans he₂
    exact (mul_le_mul hZup hGup (integral_nonneg fun x ↦ (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hJ)
  refine abs_integral_le_integral_abs.trans ?_
  have hEq (x : X) : |ψ x| = ‖A x‖ * ‖D x‖ := by
    unfold A D
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (Real.sqrt (d x)) |ψ x|, mul_assoc,
      ← Real.sqrt_mul (hd x).le, mul_inv_cancel₀ (hd x).ne', Real.sqrt_one, mul_one]
  simp_rw [hEq]
  refine (integral_mul_norm_le_sqrt_integral_sq hAI hDI).trans ?_
  rw [hAInt, mul_comm (Real.sqrt J)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDInt) (Real.sqrt_nonneg _)

end NHBandPoisson
