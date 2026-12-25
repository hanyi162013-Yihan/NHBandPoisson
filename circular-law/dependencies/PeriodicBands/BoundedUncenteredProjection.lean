module

public import PeriodicBands.CenteredCoordinateLaw
public import PeriodicBands.BoundedComplexProjectionSmallBall

/-! # Bounded uncentered laws: center their actual samples and absorb their means

The arbitrary complex shift makes the concentration estimate insensitive
to nonzero coordinate means. The law transport is measure preserving.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem complex_projection_center_shift_identity {κ ι : Type*} [Fintype ι]
    (T : Matrix κ ι ℂ) (m x : ι → ℝ) (b : κ → ℂ) (i : κ) :
    (T *ᵥ (fun j => ((x j - m j : ℝ) : ℂ))) i +
      (b i + (T *ᵥ (fun j => (m j : ℂ))) i) = (T *ᵥ (fun j => (x j : ℂ))) i + b i := by
  have hFun : (fun j => ((x j - m j : ℝ) : ℂ)) =
      (fun j => (x j : ℂ)) - (fun j => (m j : ℂ)) := by ext j; simp
  rw [hFun, Matrix.mulVec_sub]
  simp only [Pi.sub_apply]
  ring

theorem bounded_uncentered_complex_projection_smallBall {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ B)
    {v : ℝ} (hv : 0 < v) (hVariance : ∀ i, v ≤ ProbabilityTheory.variance (fun x : ℝ => x) (μ i))
    (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (b : κ → ℂ) :
    (Measure.pi μ).real {x : ι → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
      (v / 4) * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
      2 * Real.exp (-realProjectionFailureRate (2 * B) v * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
  let m : ι → ℝ := fun j => ∫ x, x ∂μ j
  let b' : κ → ℂ := fun i => b i + (T *ᵥ (fun j => (m j : ℂ))) i
  have hInt (i : ι) : Integrable (fun x : ℝ => x) (μ i) := by
    apply (MemLp.of_bound (p := (1 : ENNReal)) (by fun_prop) B ?_).integrable (by norm_num)
    simpa only [Real.norm_eq_abs] using hBound i
  have hCenterBound (i : ι) := centeredCoordinateLaw_bounded (μ i) (hBound i)
  have hCenterMean (i : ι) := centeredCoordinateLaw_mean_zero (μ i) (hInt i)
  have hCenterVar (i : ι) : v ≤ ∫ x : ℝ, x ^ 2 ∂centeredCoordinateLaw (μ i) := by
    rw [centeredCoordinateLaw_second_moment]
    exact hVariance i
  have hSmall := bounded_complex_projection_affine_smallBall (fun i => centeredCoordinateLaw (μ i))
    (by positivity : 0 ≤ 2 * B) hCenterBound hCenterMean hv hCenterVar T hT b'
  have hMP := measurePreserving_pi μ (fun i => centeredCoordinateLaw (μ i))
    (fun i => centerCoordinate_measurePreserving (μ i))
  let E : Set (ι → ℝ) := {x | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b' i‖ ^ 2) ≤
    (v / 4) * ∑ i, ∑ j, ‖T i j‖ ^ 2}
  have hEMeas : MeasurableSet E := by
    dsimp only [E]
    apply measurableSet_le
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
    · fun_prop
  have hSet : (fun x : ι → ℝ => fun j => x j - ∫ y, y ∂μ j) ⁻¹' E =
      {x : ι → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
        (v / 4) * ∑ i, ∑ j, ‖T i j‖ ^ 2} := by
    ext x
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, b', m, complex_projection_center_shift_identity]
  have hMeasure := hMP.measure_preimage hEMeas.nullMeasurableSet
  change (Measure.pi μ) ((fun x : ι → ℝ => fun j => x j - ∫ y, y ∂μ j) ⁻¹' E) = _ at hMeasure
  rw [hSet] at hMeasure
  change ENNReal.toReal ((Measure.pi μ) _) ≤ _
  rw [hMeasure]
  exact hSmall

end PeriodicBands
