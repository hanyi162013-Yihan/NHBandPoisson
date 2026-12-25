module

public import NHBandPoisson.OpenPathFlatLinearTiltedDensity
public import NHBandPoisson.OpenPathFlatGaussianCubeTail
public import NHBandPoisson.OpenPathClippedCubicWeightedComparison

/-! Cauchy–Schwarz transfers the Gaussian cube tail to a linear tilt
with bounded second exponential moment. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

theorem setIntegral_openPathFlatLinearTiltedWeight_compl_div_le {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) {n : ℕ} (v : Fin (n + 1) → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let g := openPathFlatGaussianWeight (n := n) q
    let G := openPathFlatLinearTiltedWeight q v
    let Q := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    (∫ x in (openPathIncrementCube n T)ᶜ, G x) / (∫ x, g x) ≤
      Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) * Real.exp (-((2 * (1 - q) / 9) * T ^ 2 / 2))) *
        Real.sqrt (∫ x, Real.exp (2 * (v ⬝ᵥ x)) ∂Q) := by
  intro g G Q
  let U := (openPathIncrementCube n T)ᶜ
  let ψ (x : Fin (n + 1) → ℝ) := Real.exp (v ⬝ᵥ x)
  have hU : MeasurableSet U := (measurableSet_openPathIncrementCube _ _).compl
  have hgM := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq' n
  have hg₀ (x : Fin (n + 1) → ℝ) : 0 < g x := Real.exp_pos _
  have hQ : Q = (normalizedPositiveDensityLaw volume g hgM hgI hg₀ : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hgI
  let _ : IsProbabilityMeasure Q := hQ ▸ inferInstance
  have hψM : Measurable ψ := by unfold ψ dotProduct; fun_prop
  have hEq (x : Fin (n + 1) → ℝ) : ψ x ^ 2 = Real.exp (2 * (v ⬝ᵥ x)) := by
    unfold ψ
    rw [pow_two, ← Real.exp_add, two_mul]
  have hψI : Integrable (fun x ↦ ψ x ^ 2) Q := by
    simp_rw [hEq]
    exact (openPathFlatGaussian_linearExpMoment hq hq' v 2).1
  have hψ : MemLp ψ 2 (Q.restrict U) :=
    (memLp_two_iff_integrable_sq hψM.aestronglyMeasurable).mpr hψI.integrableOn
  have hOne : MemLp (fun _ : Fin (n + 1) → ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (Q.restrict U) :=
    memLp_const _
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all (Q.restrict U) fun _ ↦ zero_le_one) (ae_of_all (Q.restrict U) fun _ ↦ (Real.exp_pos _).le) hOne
    (show MemLp ψ (ENNReal.ofReal 2) (Q.restrict U) from by simpa using hψ)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] at hCS
  have hEx : (∫ x in U, ψ x ∂Q) = (∫ x in U, G x) / (∫ x, g x) := by
    have h := integral_normalizedPositiveDensityLaw_eq_div volume hgM hgI hg₀ (U.indicator ψ)
    rw [← hQ, integral_indicator hU] at h
    have he : (fun x ↦ g x * U.indicator ψ x) = U.indicator G := by
      funext x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx, G, g, ψ, openPathFlatLinearTiltedWeight]
      · simp only [indicator_of_notMem hx, mul_zero]
    rw [he, integral_indicator hU] at h
    exact h
  rw [← hEx]
  refine hCS.trans ?_
  have hTail := measureReal_openPathFlatQuadraticIncrementLaw_map_ofLp_cube_compl_le hq hq' zero_lt_one hT n
  rw [one_mul] at hTail
  have hInt : (∫ x in U, ψ x ^ 2 ∂Q) ≤ ∫ x, Real.exp (2 * (v ⬝ᵥ x)) ∂Q := by
    rw [← show (fun x ↦ ψ x ^ 2) = (fun x ↦ Real.exp (2 * (v ⬝ᵥ x))) from funext hEq]
    exact setIntegral_le_integral hψI (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact mul_le_mul (Real.sqrt_le_sqrt hTail) (Real.sqrt_le_sqrt hInt)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end NHBandPoisson
