module

public import NHBandPoisson.ExponentialCoordinateCountBounds

/-! The whole upper coordinate process of a spherical direction has the
same extreme Poisson limit as the unnormalized exponential coordinates. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped Classical ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def centeredSphericalCoordinateProcess (W : ℕ) (u : Fin W → ℝ) : ExtremeCoordinateProcess :=
  finite (FiniteBorelObservation.ofAtoms (Finset.univ : Finset (Fin W)) (fun j ↦ (W : ℝ) * u j - Real.log W))

theorem continuous_centeredSphericalCoordinateProcess (W : ℕ) :
    Continuous (centeredSphericalCoordinateProcess W) :=
  (continuous_finite_ofAtoms _).comp (continuous_pi fun j ↦ ((continuous_apply j).const_mul _).sub continuous_const)

def centeredSphericalCoordinateProcessLaw (W : ℕ) : ProbabilityMeasure ExtremeCoordinateProcess :=
  observationLaw (sphericalCoordinateShareLaw W) (continuous_centeredSphericalCoordinateProcess W).measurable

theorem ae_unitExpSample_positive (W : ℕ) : ∀ᵐ x ∂unitExpSample W, ∀ j, 0 < x j := by
  have h0 : (expMeasure 1) {0} = 0 := by
    change (volume.withDensity (exponentialPDF 1)) {0} = _
    rw [withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hPos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    filter_upwards [ae_unitExp_nonneg, measure_eq_zero_iff_ae_notMem.mp h0] with x hx h
    have hne : x ≠ 0 := by simpa only [mem_singleton_iff] using h
    exact lt_of_le_of_ne hx hne.symm
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun _ : Fin W ↦ expMeasure 1) j).quasiMeasurePreserving.ae hPos

theorem abs_sphericalCoordinateNormalizationError_le_maximumError {W : ℕ}
    (hW : 0 < W) (x : Fin W → ℝ) (hPos : ∀ j, 0 < x j) (j : Fin W) :
    |(W : ℝ) * normalizeCoordinateWeights x j - x j| ≤
      dist (centeredExponentialMaximum W x) (centeredSphericalMaximum W (normalizeCoordinateWeights x)) := by
  let m := finiteRealMaximum W x
  let S := ∑ i : Fin W, x i
  let c := (W : ℝ) / S - 1
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hPos i) ⟨j, Finset.mem_univ _⟩
  have hMax : x j ≤ m := (finiteRealMaximum_le_iff hW x _).mp le_rfl j
  have hm : 0 ≤ m := (hPos j).le.trans hMax
  have hF : centeredSphericalMaximum W (normalizeCoordinateWeights x) - centeredExponentialMaximum W x = m * c := by
    change (W : ℝ) * finiteRealMaximum W (fun i ↦ x i / S) - Real.log W -
      (m - Real.log W) = m * c
    rw [finiteRealMaximum_div_pos hW x hS]
    change (W : ℝ) * (m / S) - Real.log W - (m - Real.log W) = m * ((W : ℝ) / S - 1)
    ring
  have hJ : (W : ℝ) * normalizeCoordinateWeights x j - x j = x j * c := by
    change (W : ℝ) * (x j / S) - x j = x j * ((W : ℝ) / S - 1)
    ring
  rw [Real.dist_eq, abs_sub_comm (centeredExponentialMaximum W x)
    (centeredSphericalMaximum W (normalizeCoordinateWeights x)), hF, hJ, abs_mul, abs_mul,
    abs_of_nonneg hm, abs_of_nonneg (hPos j).le]
  exact mul_le_mul_of_nonneg_right hMax (abs_nonneg _)

theorem abs_laplace_centeredCoordinateProcesses_le_of_good {W : ℕ} (hW : 0 < W)
    (f : CompactLaplaceTest ℝ) {a η c : ℝ} (hSupport : ∀ t < a, f.val t = 0)
    (hη : η < 1)
    (hTest : ∀ u v : ℝ, dist u v ≤ η → |f.val u - f.val v| ≤ c)
    (x : Fin W → ℝ) (hPos : ∀ j, 0 < x j)
    (hNear : dist (centeredExponentialMaximum W x) (centeredSphericalMaximum W (normalizeCoordinateWeights x)) ≤ η) :
    |(laplace (centeredExponentialCoordinateProcess W x) f : ℝ) -
      (laplace (centeredSphericalCoordinateProcess W (normalizeCoordinateWeights x)) f : ℝ)| ≤
      ((centeredExponentialExceedances W (a - 1) x).card : ℝ) * c := by
  let U (j : Fin W) := x j - Real.log W
  let V (j : Fin W) := (W : ℝ) * normalizeCoordinateWeights x j - Real.log W
  let S := centeredExponentialExceedances W (a - 1) x
  have hUV (j : Fin W) : dist (U j) (V j) ≤ η := by
    change |(x j - Real.log W) - ((W : ℝ) * normalizeCoordinateWeights x j - Real.log W)| ≤ η
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
    exact (abs_sphericalCoordinateNormalizationError_le_maximumError hW x hPos j).trans hNear
  have hOutside (j : Fin W) (hj : j ∉ S) : f.val (U j) = 0 ∧ f.val (V j) = 0 := by
    have hU : U j ≤ a - 1 := by
      apply le_of_not_gt
      intro h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hV : V j < a := by
      have h := (abs_le.mp (hUV j)).1
      change -η ≤ U j - V j at h
      linarith
    exact ⟨hSupport _ (by linarith), hSupport _ hV⟩
  have hUF : (∑ j : Fin W, f.val (U j)) = ∑ j ∈ S, f.val (U j) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ (hOutside j hj).1)
  have hVF : (∑ j : Fin W, f.val (V j)) = ∑ j ∈ S, f.val (V j) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ (hOutside j hj).2)
  change |Real.exp (-testIntegral f.val (centeredExponentialCoordinateProcess W x)) -
    Real.exp (-testIntegral f.val (centeredSphericalCoordinateProcess W (normalizeCoordinateWeights x)))| ≤ _
  rw [centeredExponentialCoordinateProcess, centeredSphericalCoordinateProcess, testIntegral_finite_ofAtoms,
    testIntegral_finite_ofAtoms]
  change |Real.exp (-(∑ j : Fin W, f.val (U j))) -
    Real.exp (-(∑ j : Fin W, f.val (V j)))| ≤ _
  rw [hUF, hVF]
  refine (abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg (fun j _ ↦ f.property _))
    (Finset.sum_nonneg (fun j _ ↦ f.property _))).trans ?_
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j _ ↦ hTest _ _ (hUV j))).trans_eq (by simp [nsmul_eq_mul, S]))

end NHBandPoisson
