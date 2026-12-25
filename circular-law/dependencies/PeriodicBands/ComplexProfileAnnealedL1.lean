module

public import PeriodicBands.ComplexGaussianProfileAreaPressure
public import PeriodicBands.ComplexFixedAspectLogReturn

/-! # Two logarithmic-return estimates and Gaussian pressure give the actual complex annealed L1 comparison -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def complexProfileAreaAbsoluteAnnealedGap (P : IndependentProfileSequence) {F : Type*}
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (n : ℕ) : ℝ :=
  ∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
    |complexFlatProfileAnnealedLogDet (fun p => laws (tags n p)) (P.S n) q.2 / P.size n -
      normalizedLogDet (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2|
    ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod (volume.restrict s)

theorem complex_profile_area_absolute_gap_bound
    (P : IndependentProfileSequence) {F : Type*} (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (hDiag : ∀ n i, 0 < P.S n i i)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hBound : ∀ z ∈ s, ‖z‖ ≤ R) (n : ℕ) :
    complexProfileAreaAbsoluteAnnealedGap P laws tags s n ≤
      complexProfileAreaAnnealedCenter P laws tags s n - complexProfileAreaMeanLog P laws tags s n +
        volume.real s / P.size n := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let μ := complexFlatEntryMeasure (fun p => laws (tags n p))
  let σ := (volume : Measure ℂ).restrict s
  let H := fun z => complexFlatProfileAnnealedLogDet (fun p => laws (tags n p)) (P.S n) z / P.size n
  have hAnn : Integrable H σ :=
    (complex_flat_profile_annealed_integrableOn _ _ (hDiag n) s hBound).div_const (P.size n)
  have hAnnJoint : Integrable (fun q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ => H q.2) (μ.prod σ) :=
    (measurePreserving_snd : MeasurePreserving Prod.snd (μ.prod σ) σ).integrable_comp_of_integrable hAnn
  have hTotal : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by simp [P.row_sum]
  have hLog := complex_profile_normalized_log_area_integrable (P.positive n)
    (fun p => laws (tags n p)) (P.S n) (P.nonneg n) hTotal s hs hz2
  have h := (complex_flat_profile_annealed_absolute_gap (P.positive n)
    (fun p => laws (tags n p)) (P.S n) (P.nonneg n) (hDiag n) (fun i => (P.row_sum n i).le)
    s hs hz2 hBound).2
  have hMean : (∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
      H q.2 - normalizedLogDet (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2 ∂μ.prod σ) =
      complexProfileAreaAnnealedCenter P laws tags s n - complexProfileAreaMeanLog P laws tags s n := by
    rw [integral_sub hAnnJoint hLog, integral_fun_snd H, probReal_univ, one_smul]
    rfl
  change complexProfileAreaAbsoluteAnnealedGap P laws tags s n ≤
    (∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
      H q.2 - normalizedLogDet (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2 ∂μ.prod σ) +
        volume.real s / P.size n at h
  rwa [hMean] at h

theorem complex_family_annealed_L1_of_log_returns
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hDim : ∀ n, b n ≤ 2 * P.size n)
    {C : ℝ} (hC : 0 ≤ C) (hEntry : ∀ n i j, P.S n i j ≤ C / b n)
    (hDiag : ∀ n i, 0 < P.S n i i)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hBound : ∀ z ∈ s, ‖z‖ ≤ R)
    (hReturnL : HasComplexProfileAreaLogReturn P laws tags s)
    (hReturnG : HasComplexProfileAreaLogReturn P (fun f => matchingComplexGaussianLaw (laws f)) tags s) :
    Tendsto (complexProfileAreaAbsoluteAnnealedGap P laws tags s) atTop (nhds 0) := by
  have hCompare := complex_matching_gaussian_unregularized_area_comparison P laws tags s hs hz2 hReturnL hReturnG
  have hGaussian := complex_matching_gaussian_area_annealed_pressure_tendsto P laws tags b hb hDim hC
    hEntry P.col_sum hDiag s hs hz2 hBound
  have hDimension : Tendsto (fun n => ((P.size n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.size_tendsto_atTop
  have hCost : Tendsto (fun n => volume.real s / P.size n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hDimension
  have hSum := (hGaussian.add hCompare).add hCost
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_)
    (by simpa only [add_zero] using hSum)
  have hAbs := complex_profile_area_absolute_gap_bound P laws tags hDiag s hs hz2 hBound n
  have h₁ := le_abs_self (complexProfileAreaAnnealedCenter P laws tags s n -
    complexProfileAreaMeanLog P (fun f => matchingComplexGaussianLaw (laws f)) tags s n)
  have h₂ := neg_le_abs (complexProfileAreaMeanLog P laws tags s n -
    complexProfileAreaMeanLog P (fun f => matchingComplexGaussianLaw (laws f)) tags s n)
  dsimp only [complexProfileAreaAbsoluteAnnealedGap] at hAbs
  linarith

theorem complex_family_fixed_aspect_annealed_L1
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (W : ℕ → ℕ) (A : ℕ) (hA : 0 < A)
    (hSize : ∀ n, 2 * W n + 1 ≤ P.size n) (hAspect : ∀ n, P.size n ≤ A * W n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hLower : ∀ n i j, Nat.dist i.val j.val ≤ W n → c / (2 * W n + 1 : ℕ) ≤ P.S n i j)
    (hUpper : ∀ n i j, P.S n i j ≤ C / (2 * W n + 1 : ℕ))
    {s : Set ℂ} (hsMeas : MeasurableSet s) (hs : volume s ≠ ∞)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hR : 0 ≤ R) (hContain : s ⊆ Metric.closedBall (0 : ℂ) R) :
    Tendsto (complexProfileAreaAbsoluteAnnealedGap P laws tags s) atTop (nhds 0) := by
  have hW : Tendsto W atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [P.size_tendsto_atTop.eventually (eventually_ge_atTop (A * B))] with n hn
    by_contra! hWB
    have hStrict := Nat.mul_lt_mul_of_pos_left hWB hA
    exact (not_lt_of_ge (hn.trans (hAspect n))) hStrict
  have hWidth : Tendsto (fun n => 2 * W n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hW
  have hDiag (n : ℕ) (i : Fin (P.size n)) : 0 < P.S n i i :=
    (div_pos hc (by positivity : (0 : ℝ) < (2 * W n + 1 : ℕ))).trans_le
      (hLower n i i (by simp))
  have hReturnL : HasComplexProfileAreaLogReturn P laws tags s :=
    complex_family_fixed_aspect_log_return P laws tags W A hA hSize hAspect hc hC hLower hUpper hsMeas hs hz2 hR hContain
  have hReturnG : HasComplexProfileAreaLogReturn P (fun f => matchingComplexGaussianLaw (laws f)) tags s :=
    complex_family_fixed_aspect_log_return P (fun f => matchingComplexGaussianLaw (laws f)) tags
      W A hA hSize hAspect hc hC hLower hUpper hsMeas hs hz2 hR hContain
  exact complex_family_annealed_L1_of_log_returns P laws tags _ hWidth
    (fun n => (hSize n).trans (by omega)) hC.le hUpper hDiag s hs hz2
    (fun z hz => by simpa only [Metric.mem_closedBall, dist_zero_right] using hContain hz) hReturnL hReturnG

end PeriodicBands
