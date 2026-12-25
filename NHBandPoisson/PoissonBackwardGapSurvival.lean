module

public import NHBandPoisson.PoissonBackwardGapIntegratedSurvival

/-! The right difference quotient of the void profile gives the
survival function of the predecessor gap at a typical switch. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measureReal_Ici_ofReal_add_right (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun h : ℝ ↦ μ.real (Ici (ENNReal.ofReal (s+h)))) (𝓝[>] (0:ℝ))
      (𝓝 (μ.real (Ioi (ENNReal.ofReal s)))) := by
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd n : 0 < d n := by dsimp [d]; positivity
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdAnti : Antitone d := by
    intro n m h
    change 1/((m:ℝ)+1) ≤ 1/((n:ℝ)+1)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let S n := Ici (ENNReal.ofReal (s+d n))
  have hMono : Monotone S := fun _ _ h ↦ Ici_subset_Ici.mpr
    (ENNReal.ofReal_le_ofReal (add_le_add_right (hdAnti h) s))
  have hUnion : (⋃ n, S n) = Ioi (ENNReal.ofReal s) := by
    ext u
    constructor
    · intro hu
      obtain ⟨n,hn⟩ := mem_iUnion.mp hu
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hs (hd n))).mpr
        (lt_add_of_pos_right _ (hd n)) |>.trans_le hn
    · intro hu
      apply mem_iUnion.mpr
      by_cases hTop : u = ∞
      · subst u
        exact ⟨0,(show ENNReal.ofReal (s+d 0) ≤ ∞ from le_top)⟩
      have hlt : s < u.toReal := by
        have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hTop).mpr hu
        rwa [ENNReal.toReal_ofReal hs] at h
      have hD : ∀ᶠ n : ℕ in atTop, d n < u.toReal-s := hd₀ (Iio_mem_nhds (sub_pos.mpr hlt))
      obtain ⟨n,hn⟩ := hD.exists
      have hn' : d n < u.toReal-s := hn
      refine ⟨n,?_⟩
      change ENNReal.ofReal (s+d n) ≤ u
      rw [← ENNReal.ofReal_toReal hTop]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hSeq := tendsto_measure_iUnion_atTop (μ := μ) hMono
  rw [hUnion] at hSeq
  have hReal : Tendsto (fun n ↦ μ.real (S n)) atTop (𝓝 (μ.real (Ioi (ENNReal.ofReal s)))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hSeq
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hBelow : ∀ᶠ n : ℕ in atTop, b < μ.real (S n) := hReal (Ioi_mem_nhds hb)
    obtain ⟨n,hn⟩ := hBelow.exists
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hd n))] with h hh
    exact hn.trans_le (measureReal_mono (Ici_subset_Ici.mpr
      (ENNReal.ofReal_le_ofReal (add_le_add_right (show h ≤ d n from hh.le) s))))
  · intro b hb
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioi 0)] with h hh
    apply lt_of_le_of_lt (measureReal_mono _) hb
    intro u hu
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hs hh)).mpr
      (lt_add_of_pos_right _ hh) |>.trans_le hu

namespace PlanarPoissonSample

theorem backwardGapIntensity_bounds_void_differenceQuotient {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) :
    poissonBackwardGapIntensity.real (Ici (ENNReal.ofReal (s+h))) ≤
      (nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h))/h ∧
    (nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h))/h ≤
      poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)) := by
  let μ := poissonBackwardGapIntensity
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure poissonBackwardGapIntensity)
  let F (t : ℝ) := μ.real (Ici (ENNReal.ofReal (s+t)))
  let V := (volume : Measure ℝ).restrict (Ioo 0 h)
  have hF : Measurable F := (measurable_poissonBackwardGapIntensity_survival s).ennreal_toReal
  have : IsFiniteMeasure V := ⟨by
    change (volume.restrict (Ioo 0 h)) univ < ∞
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hInt : Integrable F V := Integrable.of_bound hF.aestronglyMeasurable (μ.real univ)
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ F t from measureReal_nonneg)]
      exact measureReal_mono (subset_univ _))
  have hConst (c : ℝ) : (∫ _ : ℝ, c ∂V) = h*c := by
    rw [integral_const,smul_eq_mul,measureReal_def]
    change ((volume.restrict (Ioo 0 h)) univ).toReal*c = h*c
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hh.le]
  have hLo : (∫ _ : ℝ,F h ∂V) ≤ ∫ t,F t ∂V := by
    apply setIntegral_mono_on (integrable_const _) hInt measurableSet_Ioo
    intro t ht
    exact measureReal_mono (Ici_subset_Ici.mpr (ENNReal.ofReal_le_ofReal (add_le_add_right ht.2.le s)))
  have hUp : (∫ t,F t ∂V) ≤ ∫ _ : ℝ, μ.real (Ioi (ENNReal.ofReal s)) ∂V := by
    apply setIntegral_mono_on hInt (integrable_const _) measurableSet_Ioo
    intro t ht
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro u hu
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hs ht.1)).mpr
      (lt_add_of_pos_right _ ht.1) |>.trans_le hu
  rw [hConst] at hLo hUp
  have hI : nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h) = ∫ t,F t ∂V :=
    void_sub_void_eq_integral_backwardGapIntensity hs hh.le
  rw [hI]
  exact ⟨(le_div_iff₀ hh).mpr (by simpa only [mul_comm] using hLo),
    (div_le_iff₀ hh).mpr (by simpa only [mul_comm] using hUp)⟩

theorem tendsto_void_differenceQuotient_backwardGapIntensity {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun h : ℝ ↦ (nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h))/h)
      (𝓝[>] (0:ℝ)) (𝓝 (poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)))) := by
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_measureReal_Ici_ofReal_add_right poissonBackwardGapIntensity hs) tendsto_const_nhds
    (hPos.mono fun _ h ↦ (backwardGapIntensity_bounds_void_differenceQuotient hs h).1)
    (hPos.mono fun _ h ↦ (backwardGapIntensity_bounds_void_differenceQuotient hs h).2)

theorem tendsto_void_differenceQuotient_backwardGapLaw {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun h : ℝ ↦ (nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h))/h)
      (𝓝[>] (0:ℝ)) (𝓝 ((4/Real.pi)*poissonBackwardGapLaw.real (Ioi (ENNReal.ofReal s)))) := by
  have h := tendsto_void_differenceQuotient_backwardGapIntensity hs
  rw [poissonBackwardGapIntensity_eq_smul_law,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity)] at h
  exact h

end PlanarPoissonSample

end NHBandPoisson
