module

public import NHBandPoisson.CrossoverConeGaussianAlternant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The scalar Gaussian density satisfies the heat equation in its
positive variance parameter and observation coordinate. -/

@[expose] public noncomputable section

open Filter ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

theorem hasDerivAt_crossoverGaussianPDF_position {T : ℝ} (hT : 0 < T) (m z : ℝ) :
    HasDerivAt (gaussianPDFReal m T.toNNReal)
      (-(z - m) / T * gaussianPDFReal m T.toNNReal z) z := by
  let c := (Real.sqrt (2 * Real.pi * T))⁻¹
  have hExp : HasDerivAt (fun y : ℝ ↦ -(y - m) ^ 2 / (2 * T)) (-(z - m) / T) z := by
    convert (((hasDerivAt_id z).sub_const m).fun_pow 2).neg.div_const (2 * T) using 1
    all_goals first | (funext y; rfl) | (norm_num; ring)
  have h := hExp.exp.const_mul c
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ hT.le]
  convert h using 1
  unfold c
  ring

theorem deriv_deriv_crossoverGaussianPDF_position {T : ℝ} (hT : 0 < T) (m z : ℝ) :
    deriv (deriv (gaussianPDFReal m T.toNNReal)) z =
      ((z - m) ^ 2 / T ^ 2 - 1 / T) * gaussianPDFReal m T.toNNReal z := by
  have hDeriv : deriv (gaussianPDFReal m T.toNNReal) =
      fun y ↦ -(y - m) / T * gaussianPDFReal m T.toNNReal y :=
    funext fun y ↦ (hasDerivAt_crossoverGaussianPDF_position hT m y).deriv
  have hCoeff : HasDerivAt (fun y : ℝ ↦ -(y - m) / T) (-1 / T) z :=
    ((hasDerivAt_id z).sub_const m).neg.div_const T
  have h := (hCoeff.mul (hasDerivAt_crossoverGaussianPDF_position hT m z)).deriv
  change deriv (fun y ↦ -(y - m) / T * gaussianPDFReal m T.toNNReal y) z = _ at h
  rw [hDeriv, h]
  ring

theorem hasDerivAt_crossoverGaussianPDF_time {T : ℝ} (hT : 0 < T) (m z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussianPDFReal m t.toNNReal z)
      ((((z - m) ^ 2 / T ^ 2 - 1 / T) / 2) * gaussianPDFReal m T.toNNReal z) T := by
  let c : ℝ := 2 * Real.pi
  let s := Real.sqrt (c * T)
  have hc : 0 < c := by dsimp [c]; positivity
  have hCT : 0 < c * T := mul_pos hc hT
  have hs : 0 < s := Real.sqrt_pos.mpr hCT
  have hsq : s ^ 2 = c * T := Real.sq_sqrt hCT.le
  have hLinear : HasDerivAt (fun t : ℝ ↦ c * t) c T := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id T).const_mul c
  have hSqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (c * t)) (c / (2 * s)) T := by
    convert (Real.hasDerivAt_sqrt hCT.ne').comp T hLinear using 1
    all_goals first | (funext y; rfl) | ring
  have hNorm : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (c * t))⁻¹) (-(s⁻¹ / (2 * T))) T := by
    convert hSqrt.inv hs.ne' using 1
    change -(s⁻¹ / (2 * T)) = -(c / (2 * s)) / s ^ 2
    field_simp
    rw [hsq]
    dsimp [c]
    ring
  have hDen : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 T := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id T).const_mul 2
  have hExponent : HasDerivAt (fun t : ℝ ↦ -(z - m) ^ 2 / (2 * t)) ((z - m) ^ 2 / (2 * T ^ 2)) T := by
    convert (hasDerivAt_const T (-(z - m) ^ 2)).div hDen (by positivity) using 1
    ring
  have hLocal : (fun t : ℝ ↦ gaussianPDFReal m t.toNNReal z) =ᶠ[𝓝 T]
      (fun t : ℝ ↦ (Real.sqrt (c * t))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * t))) := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ ht.le]
  apply HasDerivAt.congr_of_eventuallyEq _ hLocal
  convert hNorm.mul hExponent.exp using 1
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ hT.le]
  dsimp [s, c]
  ring

theorem deriv_crossoverGaussianPDF_time_eq_half_laplacian {T : ℝ} (hT : 0 < T) (m z : ℝ) :
    deriv (fun t : ℝ ↦ gaussianPDFReal m t.toNNReal z) T =
      deriv (deriv (gaussianPDFReal m T.toNNReal)) z / 2 := by
  rw [(hasDerivAt_crossoverGaussianPDF_time hT m z).deriv,
    deriv_deriv_crossoverGaussianPDF_position hT m z]
  ring

end NHBandPoisson
