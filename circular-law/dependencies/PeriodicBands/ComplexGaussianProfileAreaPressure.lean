module

public import PeriodicBands.ComplexGaussianProfilePressure
public import PeriodicBands.ComplexFlatProfileAnnealed
public import PeriodicBands.ComplexProfileAreaComparison

/-! # Gaussian profile pressure controls the area-integrated annealed gap without a concentration argument -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem complex_gaussian_normalized_profile_pressure :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 0 < N →
      ∀ (laws : Fin N × Fin N → CenteredUnitLaw) [∀ p, IsGaussian (laws p).law],
      ∀ S : Matrix (Fin N) (Fin N) ℝ, (∀ i j, 0 ≤ S i j) →
      (∀ i, (∑ j, S i j) = 1) → (∀ j, (∑ i, S i j) = 1) →
      ∀ {width : ℕ}, 36 ≤ width → width ≤ 2 * N → ∀ {C : ℝ}, 0 ≤ C →
      (∀ i j, S i j ≤ C / width) → ∀ z : ℂ,
      let gap := complexFlatProfileAnnealedLogDet laws S z / N -
        ∫ x, normalizedLogDet (complexVarianceProfileMatrix S 0 x) z ∂complexFlatEntryMeasure laws
      0 ≤ gap ∧ gap ≤ gaussianDeterminantPressureRate c C 1 width := by
  obtain ⟨c, hc, hPressure⟩ := complex_gaussian_profile_pressure
  refine ⟨c, hc, ?_⟩
  intro N hN laws _ S hS hRow hCol width hWidth hDim C hC hEntry z
  have h := hPressure hN (fun i j => laws (i, j)) S hS hRow hCol hWidth hDim hC hEntry z
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hPoint (x : Fin N × Fin N → ℂ) :
      normalizedLogDet (complexVarianceProfileMatrix S 0 x) z =
        Real.log ‖(complexVarianceProfileMatrix S 0 x - z • 1).det‖ / N := by
    rw [normalized_log_det_reverse_shift, Fintype.card_fin]
  have hEq : complexFlatProfileAnnealedLogDet laws S z / N -
      (∫ x, normalizedLogDet (complexVarianceProfileMatrix S 0 x) z ∂complexFlatEntryMeasure laws) =
      (Real.log (∫ x, ‖(complexVarianceProfileMatrix S 0 x - z • 1).det‖ ^ 2 ∂complexFlatEntryMeasure laws) / 2 -
        ∫ x, Real.log ‖(complexVarianceProfileMatrix S 0 x - z • 1).det‖ ∂complexFlatEntryMeasure laws) / N := by
    simp_rw [hPoint]
    rw [integral_div]
    unfold complexFlatProfileAnnealedLogDet
    ring
  change 0 ≤ _ ∧ _ ≤ _
  rw [hEq]
  exact ⟨div_nonneg h.2.1 hNR.le,
    (div_le_iff₀ hNR).mpr (by simpa only [mul_comm] using h.2.2)⟩

theorem complex_gaussian_profile_area_pressure :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 0 < N →
      ∀ (laws : Fin N × Fin N → CenteredUnitLaw) [∀ p, IsGaussian (laws p).law],
      ∀ S : Matrix (Fin N) (Fin N) ℝ, (∀ i j, 0 ≤ S i j) →
      (∀ i, (∑ j, S i j) = 1) → (∀ j, (∑ i, S i j) = 1) → (∀ i, 0 < S i i) →
      ∀ {width : ℕ}, 36 ≤ width → width ≤ 2 * N → ∀ {C : ℝ}, 0 ≤ C →
      (∀ i j, S i j ≤ C / width) →
      ∀ (s : Set ℂ), volume s ≠ ∞ → IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s →
      ∀ {R : ℝ}, (∀ z ∈ s, ‖z‖ ≤ R) →
      |(∫ z in s, complexFlatProfileAnnealedLogDet laws S z / N) -
        (∫ q : (Fin N × Fin N → ℂ) × ℂ, normalizedLogDet (complexVarianceProfileMatrix S 0 q.1) q.2
          ∂(complexFlatEntryMeasure laws).prod (volume.restrict s))| ≤
        gaussianDeterminantPressureRate c C 1 width * volume.real s := by
  obtain ⟨c, hc, hPressure⟩ := complex_gaussian_normalized_profile_pressure
  refine ⟨c, hc, ?_⟩
  intro N hN laws _ S hS hRow hCol hDiag width hWidth hDim C hC hEntry s hs hz2 R hBound
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hTotal : (∑ i, ∑ j, S i j) ≤ (1 : ℝ) * N := by simp [hRow]
  have hLog := complex_profile_normalized_log_area_integrable hN laws S hS hTotal s hs hz2
  have hAnn := (complex_flat_profile_annealed_integrableOn laws S hDiag s hBound).div_const N
  rw [integral_prod_symm _ hLog, ← integral_sub hAnn hLog.integral_prod_right]
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict s)
    (f := fun z => complexFlatProfileAnnealedLogDet laws S z / N -
      ∫ x, normalizedLogDet (complexVarianceProfileMatrix S 0 x) z ∂complexFlatEntryMeasure laws)
    (ae_of_all _ (fun z => by
      have h := hPressure hN laws S hS hRow hCol hWidth hDim hC hEntry z
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2))
  simpa only [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] using h

def complexProfileAreaAnnealedCenter (P : IndependentProfileSequence) {F : Type*}
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (n : ℕ) : ℝ :=
  ∫ z in s, complexFlatProfileAnnealedLogDet (fun p => laws (tags n p)) (P.S n) z / P.size n

theorem complex_matching_gaussian_area_annealed_pressure_tendsto
    (P : IndependentProfileSequence) {F : Type*} (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hDim : ∀ n, b n ≤ 2 * P.size n)
    {C : ℝ} (hC : 0 ≤ C) (hEntry : ∀ n i j, P.S n i j ≤ C / b n)
    (hCol : ∀ n j, (∑ i, P.S n i j) = 1) (hDiag : ∀ n i, 0 < P.S n i i)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hBound : ∀ z ∈ s, ‖z‖ ≤ R) :
    Tendsto (fun n => |complexProfileAreaAnnealedCenter P laws tags s n -
      complexProfileAreaMeanLog P (fun f => matchingComplexGaussianLaw (laws f)) tags s n|) atTop (nhds 0) := by
  obtain ⟨c, hc, hPressure⟩ := complex_gaussian_profile_area_pressure
  have hRate := ((gaussian_determinant_pressure_rate_tendsto c C 1).comp hb).mul_const (volume.real s)
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (by simpa only [zero_mul] using hRate)
  filter_upwards [hb.eventually (eventually_ge_atTop 36)] with n hn
  have h := hPressure (P.positive n) (fun p => matchingComplexGaussianLaw (laws (tags n p)))
    (P.S n) (P.nonneg n) (P.row_sum n) (hCol n) (hDiag n) hn (hDim n) hC (hEntry n) s hs hz2 hBound
  have hAnn : (∫ z in s, complexFlatProfileAnnealedLogDet (fun p => laws (tags n p)) (P.S n) z / P.size n) =
      ∫ z in s, complexFlatProfileAnnealedLogDet (fun p => matchingComplexGaussianLaw (laws (tags n p)))
        (P.S n) z / P.size n := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => congrArg (fun t : ℝ => t / P.size n)
      (complex_flat_profile_annealed_law_invariant _ _ (P.S n) z))
  rw [← hAnn] at h
  exact h

end PeriodicBands
