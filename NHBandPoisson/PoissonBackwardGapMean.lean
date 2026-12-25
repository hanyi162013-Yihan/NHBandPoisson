module

public import NHBandPoisson.PoissonBackwardGapSurvival
public import NHBandPoisson.PoissonNearestSmallSeparationRate
public import Mathlib.MeasureTheory.Integral.Layercake

/-! The predecessor gap law is concentrated on finite positive
distances, and its mean equals the reciprocal switch intensity. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem lintegral_poissonBackwardGapIntensity_shifted_survival {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ t : ℝ in Ioi 0, poissonBackwardGapIntensity (Ici (ENNReal.ofReal (s+t)))) =
      ENNReal.ofReal (nearestAtomDistanceProbability s) := by
  let F (t : ℝ) := poissonBackwardGapIntensity (Ici (ENNReal.ofReal (s+t)))
  let μ := (volume : Measure ℝ).withDensity F
  let T (n : ℕ) := Ioo (0:ℝ) n
  let A (n : ℕ) := switchAfterVoidEvent s n
  have hCover : (⋃ n, T n) = Ioi (0:ℝ) := by
    ext t
    simp only [T,mem_iUnion,mem_Ioo,mem_Ioi]
    constructor
    · rintro ⟨_,ht,_⟩
      exact ht
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ⟨n,ht,hn⟩
  have hT : Monotone T := fun _ _ h ↦ Ioo_subset_Ioo_right (by exact_mod_cast h)
  have hA : Monotone A := by
    intro n m h p hp
    refine ⟨hp.1,fun he ↦ hp.2 ?_⟩
    exact le_antisymm ((measure_mono (hT h)).trans_eq he) zero_le
  let L := {p | poissonLineSwitchCount (Ioo (-s) 0) p = 0}
  have hUnion : (⋃ n, A n) =ᵐ[law] L := by
    filter_upwards [ae_poissonLineSwitchCount_Ioi_ne_zero 0] with p hp
    apply propext
    rw [mem_iUnion]
    change (∃ n, p ∈ L ∧ (poissonLineSwitchObservation p).measure (T n) ≠ 0) ↔ p ∈ L
    constructor
    · rintro ⟨_,h,_⟩
      exact h
    · intro h
      have hHit : ∃ n, (poissonLineSwitchObservation p).measure (T n) ≠ 0 := by
        by_contra! he
        apply hp
        change (poissonLineSwitchObservation p).measure (Ioi 0) = 0
        rw [← hCover]
        exact measure_iUnion_null_iff.mpr he
      obtain ⟨n,hn⟩ := hHit
      exact ⟨n,h,hn⟩
  have hMass n : μ (T n) = law (A n) := by
    rw [← expectedPoissonLineBackwardGapMeasure_probe_eq hs,
      expectedPoissonLineBackwardGapMeasure_probe_lintegral]
    exact withDensity_apply _ measurableSet_Ioo
  change (∫⁻ t : ℝ in Ioi 0, F t) = _
  rw [← withDensity_apply F measurableSet_Ioi]
  change μ (Ioi 0) = _
  rw [← hCover,hT.measure_iUnion]
  simp_rw [hMass]
  rw [← hA.measure_iUnion,measure_congr hUnion]
  have hL : law.real L = nearestAtomDistanceProbability s := by
    simpa only [zero_sub,neg_neg] using real_law_poissonLineSwitchCount_Ioo_zero
      (a := -s) (b := 0) (neg_nonpos.mpr hs)
  rw [← hL,ofReal_measureReal]

theorem lintegral_poissonBackwardGapIntensity_survival :
    (∫⁻ t : ℝ in Ioi 0, poissonBackwardGapIntensity (Ici (ENNReal.ofReal t))) = 1 := by
  simpa only [zero_add,nearestAtomDistanceProbability_zero,ENNReal.ofReal_one] using
    lintegral_poissonBackwardGapIntensity_shifted_survival (s := 0) le_rfl

theorem poissonBackwardGapIntensity_top_zero : poissonBackwardGapIntensity {∞} = 0 := by
  let c := poissonBackwardGapIntensity {∞}
  have h := lintegral_mono (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun _ ↦ c) (g := fun t ↦ poissonBackwardGapIntensity (Ici (ENNReal.ofReal t)))
    (fun t ↦ measure_mono (singleton_subset_iff.mpr
      (mem_Ici.mpr (show ENNReal.ofReal t ≤ (∞:ℝ≥0∞) from le_top))))
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioi,
    lintegral_poissonBackwardGapIntensity_survival] at h
  by_contra hNe
  change c ≠ 0 at hNe
  rw [ENNReal.mul_top hNe] at h
  exact ENNReal.one_lt_top.not_ge h

theorem poissonBackwardGapIntensity_zero_zero : poissonBackwardGapIntensity {0} = 0 := by
  have h := tendsto_void_differenceQuotient_backwardGapIntensity (s := 0) le_rfl
  rw [nearestAtomDistanceProbability_zero,ENNReal.ofReal_zero] at h
  simp only [zero_add] at h
  have hSurv : poissonBackwardGapIntensity.real (Ioi (0:ℝ≥0∞)) = 4/Real.pi :=
    tendsto_nhds_unique h tendsto_nearestAtomDistanceDisagreement_div_zero_pos
  have hMass : poissonBackwardGapIntensity.real univ = 4/Real.pi := by
    rw [measureReal_def,poissonBackwardGapIntensity_univ,ENNReal.toReal_ofReal (by positivity)]
  have hC : Ioi (0:ℝ≥0∞) = ({0}:Set ℝ≥0∞)ᶜ := by
    ext g
    change (0:ℝ≥0∞) < g ↔ g ≠ 0
    exact pos_iff_ne_zero
  rw [hC,measureReal_compl (measurableSet_singleton _),hMass] at hSurv
  apply (measureReal_eq_zero_iff (μ := poissonBackwardGapIntensity) (s := {0})).mp
  linarith

theorem ae_poissonBackwardGapLaw_pos_lt_top :
    ∀ᵐ g ∂poissonBackwardGapLaw, 0 < g ∧ g < ∞ := by
  have h0 : poissonBackwardGapLaw {0} = 0 := by
    rw [poissonBackwardGapLaw,Measure.smul_apply,smul_eq_mul,poissonBackwardGapIntensity_zero_zero,mul_zero]
  have hTop : poissonBackwardGapLaw {∞} = 0 := by
    rw [poissonBackwardGapLaw,Measure.smul_apply,smul_eq_mul,poissonBackwardGapIntensity_top_zero,mul_zero]
  have hPos : ∀ᵐ g ∂poissonBackwardGapLaw, g ≠ 0 := by
    rw [ae_iff]
    rw [show {g : ℝ≥0∞ | ¬g ≠ 0} = {0} by ext g; simp]
    exact h0
  have hFin : ∀ᵐ g ∂poissonBackwardGapLaw, g ≠ ∞ := by
    rw [ae_iff]
    rw [show {g : ℝ≥0∞ | ¬g ≠ ∞} = {∞} by ext g; simp]
    exact hTop
  filter_upwards [hPos,hFin] with g hg₀ hgT
  exact ⟨pos_iff_ne_zero.mpr hg₀,lt_top_iff_ne_top.mpr hgT⟩

theorem lintegral_poissonBackwardGapIntensity_gap :
    (∫⁻ g : ℝ≥0∞, g ∂poissonBackwardGapIntensity) = 1 := by
  have hFin : ∀ᵐ g ∂poissonBackwardGapIntensity, g ≠ ∞ := by
    rw [ae_iff]
    rw [show {g : ℝ≥0∞ | ¬g ≠ ∞} = {∞} by ext g; simp]
    exact poissonBackwardGapIntensity_top_zero
  have hMap : (fun g : ℝ≥0∞ ↦ g) =ᵐ[poissonBackwardGapIntensity] fun g ↦ ENNReal.ofReal g.toReal :=
    hFin.mono fun _ hg ↦ (ENNReal.ofReal_toReal hg).symm
  rw [lintegral_congr_ae hMap,lintegral_eq_lintegral_meas_le _
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) ENNReal.measurable_toReal.aemeasurable,
    ← lintegral_poissonBackwardGapIntensity_survival]
  apply lintegral_congr
  intro t
  apply measure_congr
  filter_upwards [hFin] with g hg
  apply propext
  change t ≤ g.toReal ↔ ENNReal.ofReal t ≤ g
  constructor
  · intro h
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hg)
  · intro h
    by_cases ht : 0 ≤ t
    · have h' := ENNReal.toReal_mono hg h
      rwa [ENNReal.toReal_ofReal ht] at h'
    · exact (le_of_not_ge ht).trans ENNReal.toReal_nonneg

theorem integral_poissonBackwardGapLaw_gap :
    (∫ g : ℝ≥0∞, g.toReal ∂poissonBackwardGapLaw) = Real.pi/4 := by
  have hFin : ∀ᵐ g ∂poissonBackwardGapIntensity, g < ∞ := by
    rw [ae_iff]
    rw [show {g : ℝ≥0∞ | ¬g < ∞} = {∞} by ext g; simp]
    exact poissonBackwardGapIntensity_top_zero
  have hm : AEMeasurable (fun g : ℝ≥0∞ ↦ g) poissonBackwardGapIntensity := measurable_id.aemeasurable
  rw [poissonBackwardGapLaw,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    integral_toReal hm hFin,lintegral_poissonBackwardGapIntensity_gap,
    ENNReal.toReal_one,mul_one]

end NHBandPoisson.PlanarPoissonSample
