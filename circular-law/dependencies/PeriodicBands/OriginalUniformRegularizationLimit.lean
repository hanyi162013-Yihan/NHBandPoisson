module

public import PeriodicBands.OriginalDiskRegularizedError

/-! # C.12 uniformly on fixed disks, in expected maximum and probability

The random maximum is an actual attained, measurable, integrable maximum.
A finite spatial mesh turns the proved pointwise original-law limit into
expected-uniform convergence. Markov's inequality gives uniform convergence
in probability for that same maximum.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem original_family_uniform_regularized_mean_convergence_C12
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    Tendsto (fun n => ∫ x, diskRegularizedError (varianceProfileMatrix (P.S n) 0 x) R η
      ∂originalFlatEntryMeasure (fun p => laws (tags n p))) atTop (nhds 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε * η / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨t, htK, htFinite, hCover⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls hδ
  let T := htFinite.toFinset
  have hMesh : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∃ w ∈ T, ‖z - w‖ < δ := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hCover hz)
    refine ⟨w, ?_, ?_⟩
    · exact htFinite.mem_toFinset.mpr hw
    · simpa only [Metric.mem_ball, dist_eq_norm] using! hzw
  have hFinite : Tendsto (fun n => ∑ w ∈ T, ∫ x,
      regularizedErrorAt (varianceProfileMatrix (P.S n) 0 x) w η
      ∂originalFlatEntryMeasure (fun p => laws (tags n p))) atTop (nhds 0) := by
    have h := tendsto_finsetSum T (fun w _ => original_family_shifted_regularized_mean_convergence_C12 P laws tags w hη)
    simpa only [regularizedErrorAt, Finset.sum_const_zero] using! h
  have hSmall := (tendsto_order.mp hFinite).2 (ε / 2) (by positivity)
  filter_upwards [hSmall] with n hn
  haveI := P.nonempty n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun x => diskRegularizedError_nonneg P _ hR hη))]
  have hBound := original_diskRegularizedError_mesh_bound P (fun p => laws (tags n p)) (P.S n) hR hη T hMesh
  have hδeq : δ / η = ε / 2 := by dsimp only [δ]; field_simp
  rw [hδeq] at hBound
  linarith

theorem original_family_uniform_regularized_probability_convergence_C12
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    {R η t : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (ht : 0 < t) :
    Tendsto (fun n => (originalFlatEntryMeasure (fun p => laws (tags n p))).real
      {x | t ≤ diskRegularizedError (varianceProfileMatrix (P.S n) 0 x) R η}) atTop (nhds 0) := by
  have hMean := original_family_uniform_regularized_mean_convergence_C12 P laws tags hR hη
  have hRate := hMean.div_const t
  apply squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
    (by simpa only [zero_div] using! hRate)
  haveI := P.nonempty n
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => diskRegularizedError_nonneg P _ hR hη))
    (original_diskRegularizedError_integrable P (fun p => laws (tags n p)) (P.S n) hR hη) t
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using! h)

end PeriodicBands
