module

public import NHBandPoisson.OpenKernelClippedHomogeneousLogRatio
public import NHBandPoisson.OpenPathFlatClippedGaussianMoment

/-! The Gaussian mean of the clipped log ratio has a small absolute
bound, and means at larger cutoffs differ only by a Gaussian tail. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

def openKernelClippedLogRatioCenter (n k : ℕ) (z : ℂ) (T : ℝ) : ℝ :=
  ∫ x, openKernelClippedHomogeneousLogRatio (n := n) k z T x
    ∂((openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp))

theorem abs_openKernelClippedLogRatioCenter_le (n k : ℕ) (z : ℂ) {T C D : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hBound : ∀ x : Fin (n + 1) → ℝ,
      |openKernelClippedHomogeneousLogRatio k z T x| ≤ D + C * ∑ i, min |x i| T) :
    |openKernelClippedLogRatioCenter n k z T| ≤
      D + C * (((n + 1 : ℕ) : ℝ) * (2 * Real.exp (1 / (2 * (2 * (1 - 2 / 5) / 9))))) := by
  let q : ℝ := 2 / 5
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  let F := openKernelClippedHomogeneousLogRatio (n := n) k z T
  let E := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9)))
  let _ : IsProbabilityMeasure μ := by
    unfold μ
    rw [openPathFlatQuadraticIncrementLaw]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hI (i : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → ℝ ↦ min |x i| T) μ := by
    refine integrable_of_measurable_abs_le (by fun_prop) (M := T) fun x ↦ ?_
    rw [abs_of_nonneg (le_min (abs_nonneg _) hT)]
    exact min_le_right _ _
  have hS (x : Fin (n + 1) → ℝ) : (∑ i, min |x i| T) ≤ ((n + 1 : ℕ) : ℝ) * T := by
    calc
      _ ≤ ∑ _i : Fin (n + 1), T := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = _ := by simp
  have hFI : Integrable F μ :=
    integrable_of_measurable_abs_le (measurable_openKernelClippedHomogeneousLogRatio n k z T)
      (fun x ↦ (hBound x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hS x) hC)))
  have hBI : Integrable (fun x : Fin (n + 1) → ℝ ↦ D + C * ∑ i, min |x i| T) μ :=
    (integrable_const D).add ((integrable_finsetSum _ (fun i _ ↦ hI i)).const_mul C)
  have hL : (∫ x, ∑ i, min |x i| T ∂μ) ≤ ((n + 1 : ℕ) : ℝ) * E := by
    rw [integral_finsetSum _ (fun i _ ↦ hI i)]
    calc
      _ ≤ ∑ _i : Fin (n + 1), E := Finset.sum_le_sum fun i _ ↦ by
        simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using
          integral_openPathFlat_clippedAbs_pow_le (q := q) (by norm_num [q]) (by norm_num [q]) hT i 1
      _ = _ := by simp
  calc
    _ ≤ ∫ x, |F x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, D + C * ∑ i, min |x i| T ∂μ := integral_mono hFI.abs hBI hBound
    _ ≤ _ := by
      have hu : μ.real univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [integral_add (integrable_const _) ((integrable_finsetSum _ (fun i _ ↦ hI i)).const_mul _),
        integral_const, hu, one_smul, integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL hC)

theorem abs_openKernelClippedLogRatioCenter_sub_le (n k : ℕ) (z : ℂ) {R T D : ℝ}
    (hRT : R ≤ T)
    (hR : ∀ x : Fin (n + 1) → ℝ, |openKernelClippedHomogeneousLogRatio k z R x| ≤ D)
    (hT : ∀ x : Fin (n + 1) → ℝ, |openKernelClippedHomogeneousLogRatio k z T x| ≤ D)
    (hR₀ : 0 ≤ R) :
    |openKernelClippedLogRatioCenter n k z T - openKernelClippedLogRatioCenter n k z R| ≤
      2 * D * (2 * ((n + 1 : ℕ) : ℝ) * Real.exp (-(2 * (1 - 2 / 5) / 9 * R ^ 2 / 2))) := by
  let q : ℝ := 2 / 5
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  let F := openKernelClippedHomogeneousLogRatio (n := n) k z T
  let G := openKernelClippedHomogeneousLogRatio (n := n) k z R
  let U := openPathIncrementCube n R
  let _ : IsProbabilityMeasure μ := by
    unfold μ
    rw [openPathFlatQuadraticIncrementLaw]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hU := measurableSet_openPathIncrementCube n R
  have hFI : Integrable F μ := integrable_of_measurable_abs_le
    (measurable_openKernelClippedHomogeneousLogRatio n k z T) hT
  have hGI : Integrable G μ := integrable_of_measurable_abs_le
    (measurable_openKernelClippedHomogeneousLogRatio n k z R) hR
  have hE : (∫ x in U, F x - G x ∂μ) = 0 := by
    have he (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : F x - G x = 0 :=
      sub_eq_zero.mpr (openKernelClippedHomogeneousLogRatio_eq_on_nested_cubes z hRT hx).symm
    rw [setIntegral_congr_fun hU he, integral_zero]
  have hG := measureReal_openPathFlatQuadraticIncrementLaw_map_ofLp_cube_compl_le
    (q := q) (by norm_num [q]) (by norm_num [q]) zero_lt_one hR₀ n
  rw [one_mul] at hG
  have hD : 0 ≤ D := (abs_nonneg (F 0)).trans (hT 0)
  have hIG : Integrable (fun x ↦ F x - G x) μ := hFI.sub hGI
  change |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ _
  rw [← integral_sub hFI hGI, ← integral_add_compl hU hIG, hE, zero_add]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ in Uᶜ, 2 * D ∂μ :=
      setIntegral_mono_on hIG.abs.integrableOn (integrable_const _).integrableOn hU.compl
        (fun x _ ↦ ((abs_sub _ _).trans (add_le_add (hT x) (hR x))).trans_eq (by ring))
    _ = (2 * D) * μ.real Uᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (mul_nonneg (by norm_num) hD)

end NHBandPoisson
