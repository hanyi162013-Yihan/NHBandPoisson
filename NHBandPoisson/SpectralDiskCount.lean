module

public import NHBandPoisson.ResolventTrace
public import NHBandPoisson.MeanSpectralDensity
public import NHBandPoisson.GaussianRowSpectralChart
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! The disk count is the contour integral of the resolvent trace.
Summing the simple scalar kernels counts algebraic multiplicities. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def eigenvalueCountIn (A : BandMatrix W ℓ) (S : Set ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j ↦ orderedEigenvalues A j∈S)).card

theorem eigenvalueCountIn_cast_eq_sum (A : BandMatrix W ℓ) (S : Set ℂ) :
    (eigenvalueCountIn A S:ℝ) = ∑ j, S.indicator (fun _ ↦ (1:ℝ)) (orderedEigenvalues A j) := by
  classical
  unfold eigenvalueCountIn
  simp only [Set.indicator_apply,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem measurable_eigenvalueCountIn_real {S : Set ℂ} (hS : MeasurableSet S) :
    Measurable (fun A : BandMatrix W ℓ ↦ (eigenvalueCountIn A S:ℝ)) := by
  simp_rw [eigenvalueCountIn_cast_eq_sum]
  exact Finset.measurable_fun_sum _ fun j _ ↦ (measurable_const.indicator hS).comp
    (measurable_orderedEigenvalues.eval (a := j))

private theorem circleIntegral_eigenvalueKernel (c w : ℂ) {R : ℝ} (hR : 0≤R)
    (hw : w∉sphere c R) :
    circleIntegral (fun z ↦ (w-z)⁻¹) c R =
      (ball c R).indicator (fun _ ↦ -(2*(Real.pi:ℂ)*Complex.I)) w := by
  have he : (fun z : ℂ ↦ (w-z)⁻¹)=(fun z ↦ (-1:ℂ)*(z-w)⁻¹) := by
    funext z
    rw [show w-z=-(z-w) by ring,inv_neg,neg_one_mul]
  rw [he,circleIntegral.integral_const_mul]
  by_cases h : w∈ball c R
  · rw [circleIntegral.integral_sub_inv_of_mem_ball h,Set.indicator_of_mem h,neg_one_mul]
  · have hn : w∉closedBall c R := by
      intro h'
      exact hw (mem_sphere.mpr (le_antisymm (mem_closedBall.mp h') (le_of_not_gt (fun he ↦ h (mem_ball.mpr he)))))
    have hDiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z-w)⁻¹) (closedBall c R) :=
      (differentiable_id.sub_const w).differentiableOn.inv (fun z hz ↦ sub_ne_zero.mpr (fun hz' ↦ hn (hz' ▸ hz)))
    have hZero := (hDiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR
    rw [hZero,mul_zero,Set.indicator_of_notMem h]

theorem shiftedBandMatrix_det_ne_zero_on_set (A : BandMatrix W ℓ) {S : Set ℂ}
    (h : ∀ j, orderedEigenvalues A j∉S) :
    ∀ z∈S, (shiftedBandMatrix A z).det≠0 := by
  intro z hz hd
  have hRoot : A.charpoly.IsRoot z := Polynomial.IsRoot.def.mpr (by
    rw [eval_charpoly_eq_det_neg_shifted,Matrix.det_neg,hd,mul_zero])
  have hm := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot
  obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp hm
  exact h j (hj.symm ▸ hz)

theorem shiftedBandMatrix_det_ne_zero_on_sphere (A : BandMatrix W ℓ) (c : ℂ) (R : ℝ)
    (h : ∀ j, orderedEigenvalues A j∉sphere c R) :
    ∀ z∈sphere c R, (shiftedBandMatrix A z).det≠0 :=
  shiftedBandMatrix_det_ne_zero_on_set A h

theorem continuousOn_eigenvalueKernel {w : ℂ} {S : Set ℂ} (h : w∉S) :
    ContinuousOn (fun z ↦ (w-z)⁻¹) S := by
  refine (continuousOn_const.sub continuousOn_id).inv₀ ?_
  intro z hz
  change w-z≠0
  intro he
  exact h ((sub_eq_zero.mp he).symm ▸ hz)

theorem circleIntegral_shiftedBandMatrix_inverse_trace_eq_diskCount (A : BandMatrix W ℓ)
    (c : ℂ) {R : ℝ} (hR : 0≤R) (h : ∀ j, orderedEigenvalues A j∉sphere c R) :
    circleIntegral (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) c R =
      -(2*(Real.pi:ℂ)*Complex.I)*(eigenvalueCountIn A (ball c R):ℂ) := by
  classical
  let f (j : Fin (Fintype.card (Site W ℓ))) (z : ℂ) := (orderedEigenvalues A j-z)⁻¹
  have hf (j : Fin (Fintype.card (Site W ℓ))) : CircleIntegrable (f j) c R := by
    exact (continuousOn_eigenvalueKernel (h j)).circleIntegrable hR
  have he : Set.EqOn (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) (fun z ↦ ∑ j, f j z) (sphere c R) :=
    fun z hz ↦ trace_shiftedBandMatrix_inverse_eq_sum A z (shiftedBandMatrix_det_ne_zero_on_sphere A c R h z hz)
  rw [circleIntegral.integral_congr hR he,circleIntegral.integral_fun_sum (fun j _ ↦ hf j)]
  have hKernel (j : Fin (Fintype.card (Site W ℓ))) :
      circleIntegral (f j) c R=(ball c R).indicator (fun _ ↦ -(2*(Real.pi:ℂ)*Complex.I)) (orderedEigenvalues A j) :=
    circleIntegral_eigenvalueKernel c _ hR (h j)
  simp only [hKernel,Set.indicator_apply,← Finset.sum_filter]
  unfold eigenvalueCountIn
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem continuousOn_shiftedBandMatrix_inverse_trace (A : BandMatrix W ℓ)
    {S : Set ℂ} (h : ∀ j, orderedEigenvalues A j∉S) :
    ContinuousOn (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) S := by
  let f (j : Fin (Fintype.card (Site W ℓ))) (z : ℂ) := (orderedEigenvalues A j-z)⁻¹
  have hf (j : Fin (Fintype.card (Site W ℓ))) : ContinuousOn (f j) S :=
    continuousOn_eigenvalueKernel (h j)
  have he : Set.EqOn (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) (fun z ↦ ∑ j, f j z) S :=
    fun z hz ↦ trace_shiftedBandMatrix_inverse_eq_sum A z (shiftedBandMatrix_det_ne_zero_on_set A h z hz)
  exact (continuousOn_finsetSum _ fun j _ ↦ hf j).congr he

theorem continuousOn_sphere_shiftedBandMatrix_inverse_trace (A : BandMatrix W ℓ) (c : ℂ)
    (R : ℝ) (h : ∀ j, orderedEigenvalues A j∉sphere c R) :
    ContinuousOn (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) (sphere c R) :=
  continuousOn_shiftedBandMatrix_inverse_trace A h

theorem circleIntegrable_shiftedBandMatrix_inverse_trace (A : BandMatrix W ℓ) (c : ℂ)
    {R : ℝ} (hR : 0≤R) (h : ∀ j, orderedEigenvalues A j∉sphere c R) :
    CircleIntegrable (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) c R :=
  (continuousOn_sphere_shiftedBandMatrix_inverse_trace A c R h).circleIntegrable hR

end NHBandPoisson
