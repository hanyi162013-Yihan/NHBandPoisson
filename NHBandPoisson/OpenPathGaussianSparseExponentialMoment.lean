module

public import NHBandPoisson.OpenPathGaussianLargeCoordinates
public import NHBandPoisson.NormalizedPositiveDensityTestIntegrable
public import NHBandPoisson.PositiveDensityMoments

/-! The quadratic exponential penalty supported on large coordinates
has a normalized moment bounded by the same finite binomial sum. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

theorem openPathFlatGaussian_exp_largeCoordinateSquareSum_le {n : ℕ} {T b : ℝ}
    (hT : 0 ≤ T) (hb : b ≤ 1 / 9) :
    let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp)
    let f (x : Fin (n + 1) → ℝ) := Real.exp (b * openPathLargeCoordinateSquareSum T x)
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ (1 + 2 * Real.exp (-(1 / 9 - b) * T ^ 2)) ^ (n + 1) := by
  intro μ f
  let g := openPathFlatGaussianWeight (n := n) (2 / 5)
  let U := openPathIncrementCube n T
  let Z := ∫ x, g x
  have hU : MeasurableSet U := measurableSet_openPathIncrementCube _ _
  have hgM := measurable_openPathFlatGaussianWeight (2 / 5) n
  have hgI := integrable_openPathFlatGaussianWeight (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) n
  have hg₀ (x : Fin (n + 1) → ℝ) : 0 < g x := Real.exp_pos _
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hgM hgI hg₀
  have hμ : μ = (normalizedPositiveDensityLaw volume g hgM hgI hg₀ : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density (by norm_num) (by norm_num) n hgI
  have hOn (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : g x * f x = g x := by
    change g x * Real.exp (b * (∑ i, if T < |x i| then x i ^ 2 else 0)) = g x
    simp only [not_lt.mpr (mem_openPathIncrementCube.mp hx _), ite_false, Finset.sum_const_zero, mul_zero,
      Real.exp_zero, mul_one]
  have hInside : IntegrableOn (fun x ↦ g x * f x) U :=
    hgI.integrableOn.congr_fun (fun x hx ↦ (hOn x hx).symm) hU
  have hOutside := integral_openPathFlatGaussianWeight_exp_largeCoordinateSquareSum_compl_le
    (n := n) hT hb
  have hI : Integrable (fun x ↦ g x * f x) := integrableOn_univ.mp (by
    rw [← union_compl_self U]
    exact hInside.union hOutside.1)
  refine ⟨by rw [hμ, integrable_normalizedPositiveDensityLaw_iff]; exact hI, ?_⟩
  rw [hμ, integral_normalizedPositiveDensityLaw_eq_div]
  apply (div_le_iff₀ hZ).mpr
  rw [← integral_add_compl hU hI, setIntegral_congr_fun hU hOn]
  have hIn := setIntegral_le_integral (s := U) hgI (ae_of_all _ fun x ↦ (hg₀ x).le)
  exact (add_le_add hIn hOutside.2).trans_eq (by unfold Z; ring)

end NHBandPoisson
