module

public import NHBandPoisson.AffineExceptionalRoots
public import NHBandPoisson.GaussianPencilRootCount

/-! The Gaussian pencil comparison for the full companion count,
including deterministic roots omitted by the coordinate chart. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

set_option maxHeartbeats 1700000 in
theorem gaussianPencil_controls_expected_fullRootCount {σ : ℝ≥0} (hσ : 0<σ)
    (b : J → ℂ) (hb : ∃ j, b j≠0) (z : ℂ)
    (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun w ↦ a w j) univ) (hm : AnalyticOnNhd ℂ m univ)
    (u : ℂ) (r : ℝ) (i : J) (hPin : a z i=0)
    {H G : ℂ × (J → ℂ) → ℝ≥0∞} (hH : Measurable H) (hG : Measurable G)
    (hHcount : ∀ c x, H (c,gaussianRowAtAction b (c*z) x)=gaussianAffineRegularRootCount a m c u r i x)
    (hGcount : ∀ c x, G (c,gaussianRowAtAction b (c*z) x)=
      ((affineRootsAwayFromPin a m c z u r x).encard:ℝ≥0∞))
    (hCommon : ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ),
      ∀ w, a w i=0 →
        (gaussianRowAction (a w) x+1*m w=0 ↔ (∀ j, a w j=0) ∧ m w=0))
    (hSimple : ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ),
      ∀ w∈affineRootsAwayFromPin a m 1 z u r x,
        gaussianRowAction (fun j ↦ deriv (fun v ↦ a v j) w) x+1*deriv m w≠0) :
    let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
    ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(gaussianRowActionVariance σ b:ℝ))))*
      (∫⁻ x, G (1,gaussianRowAtAction b z x) ∂μ)≤
      4*∫⁻ q, G (gaussianPencilRow b z q) ∂μ.prod μ := by
  intro μ
  let ν := circularGaussian (gaussianRowActionVariance σ b)
  let Q := ((commonAffineRoots a m z u r).encard:ℝ≥0∞)
  let w := ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(gaussianRowActionVariance σ b:ℝ))))
  let F (c : ℂ) (x : J → ℂ) := (c,gaussianRowAtAction b (c*z) x)
  have hP : (∫⁻ x, G (F 1 x) ∂μ) = (∫⁻ x, H (F 1 x) ∂μ)+Q := by
    have hEq : ∀ᵐ x ∂μ, G (F 1 x)=H (F 1 x)+Q := by
      filter_upwards [hCommon,hSimple] with x hx hc
      exact (hGcount 1 x).trans ((affineRootsAwayFromPin_count_eq_regular_add_common
        a m 1 z u r i x hPin hx hc).trans (congrArg (· + Q) (hHcount 1 x).symm))
    rw [lintegral_congr_ae hEq,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  have hFH : (∫⁻ q, H (gaussianPencilRow b z q) ∂μ.prod μ) =
      ∫⁻ v : ℂ × ℂ, ∫⁻ x, H (F (pencilRowCoeff z v) x) ∂μ ∂ν.prod ν :=
    lintegral_gaussianPencilRow hσ b hb z hH
  have hFG : (∫⁻ q, G (gaussianPencilRow b z q) ∂μ.prod μ) =
      ∫⁻ v : ℂ × ℂ, ∫⁻ x, G (F (pencilRowCoeff z v) x) ∂μ ∂ν.prod ν :=
    lintegral_gaussianPencilRow hσ b hb z hG
  have hFull : (∫⁻ q, H (gaussianPencilRow b z q) ∂μ.prod μ)+Q≤
      ∫⁻ q, G (gaussianPencilRow b z q) ∂μ.prod μ := by
    have hConst : (∫⁻ _v : ℂ × ℂ, Q ∂ν.prod ν)=Q := by
      rw [lintegral_const,measure_univ,mul_one]
    rw [hFH,hFG,← hConst]
    rw [← lintegral_add_right _ measurable_const]
    apply lintegral_mono
    intro v
    have hLe (x : J → ℂ) :
        H (F (pencilRowCoeff z v) x)+Q≤G (F (pencilRowCoeff z v) x) := by
      rw [hHcount,hGcount]
      exact gaussianAffineRegularRootCount_add_common_le a m (pencilRowCoeff z v) z u r i x hPin
    change (∫⁻ x, H (F (pencilRowCoeff z v) x) ∂μ)+Q≤∫⁻ x, G (F (pencilRowCoeff z v) x) ∂μ
    have he : (∫⁻ x, H (F (pencilRowCoeff z v) x)+Q ∂μ) =
        (∫⁻ x, H (F (pencilRowCoeff z v) x) ∂μ)+Q := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    rw [← he]
    exact lintegral_mono hLe
  have hW : w≤1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hR := gaussianPencil_controls_expected_regularRootCount hσ b hb z a m ha hm u r i hH hHcount
  change w*(∫⁻ x, G (1,gaussianRowAtAction b z x) ∂μ)≤_
  have hP' : (∫⁻ x, G (1,gaussianRowAtAction b z x) ∂μ) =
      (∫⁻ x, H (1,gaussianRowAtAction b z x) ∂μ)+Q := by
    simpa only [F,one_mul] using hP
  rw [hP',mul_add]
  calc
    _ ≤ 4*(∫⁻ q, H (gaussianPencilRow b z q) ∂μ.prod μ)+4*Q :=
      add_le_add hR (mul_le_mul_of_nonneg_right (hW.trans (by norm_num)) zero_le)
    _ = 4*((∫⁻ q, H (gaussianPencilRow b z q) ∂μ.prod μ)+Q) := (mul_add ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hFull zero_le

end NHBandPoisson
