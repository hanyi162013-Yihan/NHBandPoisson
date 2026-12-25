module

public import NHBandPoisson.GinibreCircleHeatLaw
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Probability.Moments.SubGaussian

/-! The circle heat law inherits Gaussian tails and all fixed
moment scales from the real Gaussian through the quotient norm. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem ginibreGaussianReal_hasSubgaussianMGF (t : ℝ≥0) :
    HasSubgaussianMGF id t (gaussianReal 0 t) := by
  refine ⟨integrable_exp_mul_gaussianReal,fun s ↦ ?_⟩
  rw [mgf_id_gaussianReal]
  simp

theorem measure_ginibreGaussianReal_abs_ge_le (t : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    gaussianReal 0 t {x | δ ≤ |x|} ≤ 2*ENNReal.ofReal (Real.exp (-δ^2/(2*(t:ℝ)))) := by
  let μ := gaussianReal 0 t
  let A : Set ℝ := {x | δ ≤ x}
  let B : Set ℝ := {x | δ ≤ -x}
  let b := ENNReal.ofReal (Real.exp (-δ^2/(2*(t:ℝ))))
  have hP := ginibreGaussianReal_hasSubgaussianMGF t
  have hA : μ A ≤ b := by
    have h := ENNReal.ofReal_le_ofReal (hP.measure_ge_le hδ)
    change ENNReal.ofReal (μ A).toReal ≤ b at h
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have hB : μ B ≤ b := by
    have h := ENNReal.ofReal_le_ofReal (hP.neg.measure_ge_le hδ)
    change ENNReal.ofReal (μ B).toReal ≤ b at h
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  calc
    _ ≤ μ (A ∪ B) := measure_mono fun x hx ↦ by
      change δ ≤ |x| at hx
      change δ ≤ x ∨ δ ≤ -x
      rcases le_total 0 x with h | h
      · exact Or.inl (by simpa only [abs_of_nonneg h] using hx)
      · exact Or.inr (by simpa only [abs_of_nonpos h] using hx)
    _ ≤ μ A+μ B := measure_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add hA hB

theorem measure_ginibreCircleHeatLaw_norm_ge_le (T : ℝ) (t : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ginibreCircleHeatLaw T t {x | δ ≤ ‖x‖} ≤ 2*ENNReal.ofReal (Real.exp (-δ^2/(2*(t:ℝ)))) := by
  have hU : MeasurableSet {x : AddCircle T | δ ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  change ((gaussianReal 0 t).map ((↑) : ℝ → AddCircle T)) _ ≤ _
  rw [Measure.map_apply (AddCircle.measurable_mk' (a:=T)) hU]
  refine (measure_mono fun x hx ↦ ?_).trans (measure_ginibreGaussianReal_abs_ge_le t hδ)
  exact hx.trans (by simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S:=AddSubgroup.zmultiples T) (m:=x)))

theorem eLpNorm_id_ginibreGaussianReal_scale (p : ℝ≥0∞) (t : ℝ≥0) :
    eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 t) =
      ENNReal.ofReal (Real.sqrt (t:ℝ))*eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1) := by
  let c := Real.sqrt (t:ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hMap : (gaussianReal 0 1).map (fun x ↦ c*x) = gaussianReal 0 t := by
    rw [gaussianReal_map_const_mul, mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt t.coe_nonneg
  have hC : Continuous (fun x : ℝ ↦ c*x) := continuous_const.mul continuous_id
  rw [← hMap,eLpNorm_map_measure continuous_id.aestronglyMeasurable hC.measurable.aemeasurable]
  change eLpNorm (c • (id : ℝ → ℝ)) p (gaussianReal 0 1) = _
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hc]

theorem eLpNorm_id_ginibreCircleHeatLaw_le (T : ℝ) (p : ℝ≥0∞) (t : ℝ≥0) :
    eLpNorm (id : AddCircle T → AddCircle T) p (ginibreCircleHeatLaw T t) ≤
      ENNReal.ofReal (Real.sqrt (t:ℝ))*eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1) := by
  let π : ℝ → AddCircle T := (↑)
  have hπ : Continuous π := AddCircle.continuous_mk' T
  change eLpNorm (id : AddCircle T → AddCircle T) p ((gaussianReal 0 t).map π) ≤ _
  rw [eLpNorm_map_measure continuous_id.aestronglyMeasurable hπ.measurable.aemeasurable,
    ← eLpNorm_id_ginibreGaussianReal_scale]
  exact eLpNorm_mono hπ.aestronglyMeasurable fun x ↦
    QuotientAddGroup.norm_mk_le_norm (S:=AddSubgroup.zmultiples T) (m:=x)

end NHBandPoisson
