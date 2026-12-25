module

public import PeriodicBands.ComplexFixedAspectAreaConvergence
public import PeriodicBands.ComplexSpectralDistanceLimit

/-! # Fixed comparable square partitions allow atoms at zero

A fixed number of complete diagonal squares, each comparable to the ambient
size, suffices for expected local L1 circular convergence. Off-diagonal
support is unrestricted. The hypotheses concern only the deterministic
variance profile; no endpoint logarithmic moment is used.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem profile_ambient_weight_bounds_at_dimension_scale {M : ℕ} (hM : 0 < M)
    (S : Matrix (Fin M) (Fin M) ℝ) {c C : ℝ} (i j : Fin M)
    (hLower : c / M ≤ S i j) (hUpper : S i j ≤ C / M) :
    profileAmbientWeights S i j ∈ Set.Icc (Real.sqrt c) (Real.sqrt C) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hLow : c ≤ (M : ℝ) * S i j := by
    simpa only [mul_comm] using (div_le_iff₀ hMR).mp hLower
  have hHigh : (M : ℝ) * S i j ≤ C := by
    simpa only [mul_comm] using (le_div_iff₀ hMR).mp hUpper
  have hEq : profileAmbientWeights S i j = Real.sqrt ((M : ℝ) * S i j) := by
    rw [Real.sqrt_mul hMR.le]
    rfl
  rw [hEq]
  exact ⟨Real.sqrt_le_sqrt hLow, Real.sqrt_le_sqrt hHigh⟩

theorem comparable_square_partition_diagonal_positive
    (P : IndependentProfileSequence) (v : ℕ → ℕ → ℕ) (r : ℕ)
    (e : (n : ℕ) → VariableBlockIndex (v n) r ≃ Fin (P.size n))
    {c : ℝ} (hc : 0 < c)
    (hLower : ∀ n k (hk : k < r) (i j : Fin (v n k)),
      c / P.size n ≤ P.S n (e n (variableBlockInclusion (v n) r k hk i))
        (e n (variableBlockInclusion (v n) r k hk j))) :
    ∀ n i, 0 < P.S n i i := by
  intro n i
  obtain ⟨k, hk, j, hj⟩ := variableBlockInclusion_exhausts (v n) r ((e n).symm i)
  have hRead : e n (variableBlockInclusion (v n) r k hk j) = i := by rw [hj]; exact (e n).apply_symm_apply i
  have h := hLower n k hk j j
  rw [hRead] at h
  exact (div_pos hc (by exact_mod_cast P.positive n)).trans_le h

theorem complex_family_comparable_squares_disk_joint
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (v : ℕ → ℕ → ℕ) (r : ℕ) (hDim : ∀ n, variableBlockDimension (v n) r = P.size n)
    (e : (n : ℕ) → VariableBlockIndex (v n) r ≃ Fin (P.size n))
    (A : ℕ) (hA : 0 < A) (hAspect : ∀ᶠ n : ℕ in atTop, ∀ k < r, P.size n ≤ A * v n k)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hLower : ∀ n k (hk : k < r) (i j : Fin (v n k)),
      c / P.size n ≤ P.S n (e n (variableBlockInclusion (v n) r k hk i))
        (e n (variableBlockInclusion (v n) r k hk j)))
    (hUpper : ∀ n i j, P.S n i j ≤ C / P.size n)
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ n, Integrable (fun q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ =>
      circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2)
      ((complexFlatEntryMeasure (fun p => laws (tags n p))).prod
        (volume.restrict (Metric.closedBall (0 : ℂ) R)))) ∧
    Tendsto (fun n => ∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
      circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2
      ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod
        (volume.restrict (Metric.closedBall (0 : ℂ) R))) atTop (nhds 0) := by
  let s := Metric.closedBall (0 : ℂ) R
  have hs : (volume : Measure ℂ) s ≠ ∞ := (isCompact_closedBall (0 : ℂ) R).measure_ne_top
  have hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) (by fun_prop)
  have hWeights : ∀ᶠ n : ℕ in atTop, ∀ k (hk : k < r) (i j : Fin (v n k)),
      profileAmbientWeights (P.S n) (e n (variableBlockInclusion (v n) r k hk i))
        (e n (variableBlockInclusion (v n) r k hk j)) ∈ Set.Icc (Real.sqrt c) (Real.sqrt C) :=
    Eventually.of_forall (fun n k hk i j => profile_ambient_weight_bounds_at_dimension_scale
      (P.positive n) (P.S n) _ _ (hLower n k hk i j) (hUpper n _ _))
  have hReturnL : HasComplexProfileAreaLogReturn P laws tags s :=
    complex_family_local_square_log_return P laws tags v r hDim e A hA hAspect
      (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hC) hWeights measurableSet_closedBall hs hz2 hR (Set.Subset.refl s)
  have hReturnG : HasComplexProfileAreaLogReturn P (fun f => matchingComplexGaussianLaw (laws f)) tags s :=
    complex_family_local_square_log_return P (fun f => matchingComplexGaussianLaw (laws f)) tags
      v r hDim e A hA hAspect (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hC) hWeights
      measurableSet_closedBall hs hz2 hR (Set.Subset.refl s)
  have hDiag := comparable_square_partition_diagonal_positive P v r e hc hLower
  have hL1 := complex_family_annealed_L1_of_log_returns P laws tags P.size P.size_tendsto_atTop
    (fun n => by omega) hC.le hUpper hDiag s hs hz2
    (fun z hz => by simpa only [s, Metric.mem_closedBall, dist_zero_right] using hz) hReturnL hReturnG
  have hCalibration := complex_family_annealed_circular_calibration_any_size P laws tags R
  have hTriangle (n : ℕ) := complex_circular_area_triangle (P.positive n) (fun p => laws (tags n p))
    (P.S n) (P.nonneg n) (hDiag n) (fun i => (P.row_sum n i).le) R
  refine ⟨fun n => (hTriangle n).1, ?_⟩
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) (fun n => (hTriangle n).2)
  simpa only [add_zero, complexProfileAreaAbsoluteAnnealedGap, s] using hL1.add hCalibration

theorem complex_family_comparable_squares_circular_law
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (v : ℕ → ℕ → ℕ) (r : ℕ) (hDim : ∀ n, variableBlockDimension (v n) r = P.size n)
    (e : (n : ℕ) → VariableBlockIndex (v n) r ≃ Fin (P.size n))
    (A : ℕ) (hA : 0 < A) (hAspect : ∀ᶠ n : ℕ in atTop, ∀ k < r, P.size n ≤ A * v n k)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hLower : ∀ n k (hk : k < r) (i j : Fin (v n k)),
      c / P.size n ≤ P.S n (e n (variableBlockInclusion (v n) r k hk i))
        (e n (variableBlockInclusion (v n) r k hk j)))
    (hUpper : ∀ n i j, P.S n i j ≤ C / P.size n) :
    (∀ R : ℝ, 0 ≤ R → Tendsto (fun n => ∫ x,
      (∫ z in Metric.closedBall (0 : ℂ) R,
        circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 x) z)
      ∂complexFlatEntryMeasure (fun p => laws (tags n p))) atTop (nhds 0)) ∧
    Tendsto (fun n => ∫ x,
      boundedLipschitzDist (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
        (diskProbabilityMeasure 1) ∂complexFlatEntryMeasure (fun p => laws (tags n p))) atTop (nhds 0) ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun n =>
      (complexFlatEntryMeasure (fun p => laws (tags n p))).real
        {x | t ≤ boundedLipschitzDist (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
          (diskProbabilityMeasure 1)}) atTop (nhds 0) := by
  have hLocal (R : ℝ) (hR : 0 ≤ R) : Tendsto (fun n => ∫ x,
      (∫ z in Metric.closedBall (0 : ℂ) R,
        circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 x) z)
      ∂complexFlatEntryMeasure (fun p => laws (tags n p))) atTop (nhds 0) := by
    have h := complex_family_comparable_squares_disk_joint P laws tags v r hDim e A hA hAspect hc hC hLower hUpper hR
    apply h.2.congr'
    exact Eventually.of_forall (fun n => integral_prod _ (h.1 n))
  have hMean := complex_mean_spectral_distance_of_local_potentials P (fun n p => laws (tags n p)) hLocal
  exact ⟨hLocal, hMean, fun _ ht =>
    complex_spectral_distance_probability_of_mean P (fun n p => laws (tags n p)) hMean ht⟩

end PeriodicBands
