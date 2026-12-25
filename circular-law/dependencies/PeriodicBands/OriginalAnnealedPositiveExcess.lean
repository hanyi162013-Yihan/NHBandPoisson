module

public import PeriodicBands.OriginalProfileAnnealedPotential
public import PeriodicBands.LogEnergyUpperLoss
public import PeriodicBands.ProbabilityAreaBudgets
public import PeriodicBands.ExtendedMatrixLogArea
public import PeriodicBands.OriginalProfilePotentialL2

/-! # The original potential exceeds its annealed center by at most area/(2M) in mean -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem max_zero_div_positive (t : ℝ) {M : ℝ} (hM : 0 < M) :
    max 0 (t / M) = max 0 t / M := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht, max_eq_right (div_nonneg ht hM.le)]
  · rw [max_eq_left (le_of_not_ge ht), max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hM.le), zero_div]

theorem original_profile_det_square_integrable {M : ℕ}
    (laws : Fin M → Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) :
    Integrable (fun x : Fin M → Fin M → ℝ => ‖(varianceProfileMatrix S 0 (Function.uncurry x) - z • 1).det‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have h := original_deformed_determinant_square_integrable laws
    (fun i j => (Real.sqrt (S i j) : ℂ)) (-z • (1 : Matrix (Fin M) (Fin M) ℂ))
  have hMatrix (x : Fin M → Fin M → ℝ) : varianceProfileMatrix S 0 (Function.uncurry x) - z • 1 =
      fun i j => (Real.sqrt (S i j) : ℂ) * (x i j : ℂ) + (-z • (1 : Matrix (Fin M) (Fin M) ℂ)) i j := by
    ext i j
    simp only [varianceProfileMatrix, Matrix.sub_apply, Matrix.zero_apply, add_zero,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Function.uncurry_apply_pair]
    ring
  simpa only [hMatrix] using h

theorem original_profile_annealed_positive_excess {M : ℕ} (hM : 0 < M)
    (laws : Fin M → Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) (s : Set ℂ) (hFinite : volume s ≠ ∞) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let E := fun q : (Fin M → Fin M → ℝ) × ℂ => max 0
      (normalizedLogDet (varianceProfileMatrix S 0 (Function.uncurry q.1)) q.2 -
        originalProfileAnnealedLogDet laws S q.2 / M)
    Integrable E (μ.prod (volume.restrict s)) ∧
      (∫ q, E q ∂μ.prod (volume.restrict s)) ≤ volume.real s / (2 * M) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let σ := (volume : Measure ℂ).restrict s
  letI : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hFinite⟩
  let X := fun x : Fin M → Fin M → ℝ => varianceProfileMatrix S 0 (Function.uncurry x)
  let f := fun q : (Fin M → Fin M → ℝ) × ℂ => ‖(X q.1 - q.2 • 1).det‖ ^ 2
  let Q := fun z => ∫ x, f (x, z) ∂μ
  let L := fun q : (Fin M → Fin M → ℝ) × ℂ => relativePositiveLogEnergy (f q) (Q q.2)
  have hXm : Measurable X := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [X, varianceProfileMatrix, Function.uncurry_apply_pair, Matrix.zero_apply, add_zero]
    fun_prop
  have hShift : Measurable (fun q : (Fin M → Fin M → ℝ) × ℂ => X q.1 - q.2 • 1) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hfm : Measurable f := (continuous_id.matrix_det.measurable.comp hShift).norm.pow_const 2
  have hQm : Measurable Q := (hfm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hQ (z : ℂ) : 0 < Q z := original_profile_determinant_second_moment_positive laws S hDiag z
  have hLm : Measurable L := by
    dsimp only [L, relativePositiveLogEnergy]
    exact (measurable_const.max (Real.measurable_log.comp (hfm.div (hQm.comp measurable_snd)))).div_const 2
  have hEach (z : ℂ) : Integrable (fun x => L (x, z)) μ ∧ (∫ x, L (x, z) ∂μ) ≤ 1 / 2 := by
    have hI := original_profile_det_square_integrable laws S z
    have hFz : Measurable (fun x => f (x, z)) := hfm.comp (measurable_id.prodMk measurable_const)
    exact ⟨relative_positive_log_energy_integrable μ _ hFz hI (fun _ => sq_nonneg _) (hQ z),
      relative_positive_log_energy_integral_bound μ _ hFz hI (fun _ => sq_nonneg _) (hQ z) rfl⟩
  have hL := probability_times_area_integral_bound μ σ L hLm
    (fun q => (relative_positive_log_energy_bounds (sq_nonneg _) (hQ q.2)).1)
    (fun z => (hEach z).1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun z => (hEach z).2)
  have hMass : σ.real Set.univ = volume.real s := by simp only [σ, measureReal_def, Measure.restrict_apply_univ]
  rw [hMass] at hL
  have hAE := random_planar_characteristic_ne_zero μ hM X hXm s
  have hEq : (fun q : (Fin M → Fin M → ℝ) × ℂ => max 0 (normalizedLogDet (X q.1) q.2 -
      originalProfileAnnealedLogDet laws S q.2 / M)) =ᵐ[μ.prod σ] (fun q => L q / M) := by
    filter_upwards [hAE] with q hq
    have hShiftNe : (X q.1 - q.2 • 1).det ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [← characteristic_determinant_reverse_shift_norm]
      exact norm_ne_zero_iff.mpr hq
    have hRel := relative_positive_log_energy_norm_eq hShiftNe (hQ q.2)
    rw [normalized_log_det_reverse_shift, Fintype.card_fin]
    change max 0 (Real.log ‖(X q.1 - q.2 • 1).det‖ / M - ((1 / 2) * Real.log (Q q.2)) / M) = L q / M
    rw [← sub_div, max_zero_div_positive _ (by exact_mod_cast hM)]
    have hHalf : (1 / 2 : ℝ) * Real.log (Q q.2) = Real.log (Q q.2) / 2 := by ring
    rw [hHalf, ← hRel]
  refine ⟨(hL.1.div_const M).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_div]
  have h := div_le_div_of_nonneg_right hL.2 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  convert h using 1 <;> ring

end PeriodicBands
