module

public import NHBandPoisson.PoissonVoidSecondDerivative
public import Mathlib.MeasureTheory.Group.Prod

/-! The real backward and forward waits have joint density
equal to the gap-intensity density evaluated at their sum. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_Ioi_comp_add_left (a b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in Ioi b, f (a+x)) = ∫⁻ x in Ioi (a+b), f x := by
  let g (x : ℝ) := a+x
  have hG : MeasurePreserving g (volume : Measure ℝ) volume := measurePreserving_add_left volume a
  have h := hG.setLIntegral_comp_preimage (s := Ioi (a+b)) measurableSet_Ioi hf
  have hPre : g ⁻¹' Ioi (a+b) = Ioi b := by
    ext x
    change a+b < a+x ↔ b < x
    exact add_lt_add_iff_left a
  rwa [hPre] at h

namespace PlanarPoissonSample

def poissonRealSwitchWaitPair (a : ℝ) (p : State) : ℝ × ℝ :=
  ((backwardSwitchWait a p).toReal,(forwardSwitchWait a p).toReal)

theorem measurable_poissonRealSwitchWaitPair (a : ℝ) : Measurable (poissonRealSwitchWaitPair a) :=
  (ENNReal.measurable_toReal.comp (measurable_backwardSwitchWait a)).prodMk
    (ENNReal.measurable_toReal.comp (measurable_forwardSwitchWait a))

def poissonRealSwitchWaitLaw (a : ℝ) : Measure (ℝ × ℝ) := law.map (poissonRealSwitchWaitPair a)

instance (a : ℝ) : IsProbabilityMeasure (poissonRealSwitchWaitLaw a) :=
  ⟨by rw [poissonRealSwitchWaitLaw,Measure.map_apply (measurable_poissonRealSwitchWaitPair a)
    MeasurableSet.univ,preimage_univ,measure_univ]⟩

def poissonRealSwitchWaitDensity : (ℝ × ℝ) → ℝ≥0∞ :=
  (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)).indicator (fun p ↦ poissonBackwardGapIntensityDensity (p.1+p.2))

theorem measurable_poissonRealSwitchWaitDensity : Measurable poissonRealSwitchWaitDensity :=
  (measurable_poissonBackwardGapIntensityDensity.comp (measurable_fst.add measurable_snd)).indicator
    (measurableSet_Ioi.prod measurableSet_Ioi)

private theorem lintegral_Ioi_poissonBackwardGapRealIntensity_tail {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫⁻ x in Ioi s, poissonBackwardGapRealIntensity (Ioi (x+t))) =
      ENNReal.ofReal (nearestAtomDistanceProbability (s+t)) := by
  let F (b : ℝ) := poissonBackwardGapRealIntensity (Ioi (b+t))
  have hF : Measurable F := Antitone.measurable fun _ _ h ↦
    measure_mono (Ioi_subset_Ioi (add_le_add_left h t))
  change (∫⁻ x in Ioi s, F x) = _
  have h := lintegral_Ioi_comp_add_left s 0 hF
  rw [add_zero] at h
  rw [← h,← lintegral_poissonBackwardGapIntensity_shifted_survival (add_nonneg hs ht)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi 0) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  change poissonBackwardGapRealIntensity (Ioi (s+x+t)) =
    poissonBackwardGapIntensity (Ici (ENNReal.ofReal (s+t+x)))
  rw [show s+x+t = s+t+x by ring]
  let r := s+t+x
  calc
    poissonBackwardGapRealIntensity (Ioi r) =
        ENNReal.ofReal (poissonBackwardGapRealIntensity.real (Ioi r)) :=
          (ofReal_measureReal (μ := poissonBackwardGapRealIntensity) (s := Ioi r)).symm
    _ = ENNReal.ofReal (poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal r))) :=
      congrArg ENNReal.ofReal (poissonBackwardGapRealIntensity_real_Ioi (add_nonneg (add_nonneg hs ht) hx'.le))
    _ = poissonBackwardGapIntensity (Ioi (ENNReal.ofReal r)) := ofReal_measureReal
    _ = poissonBackwardGapIntensity (Ici (ENNReal.ofReal r)) := measure_congr Ioi_ae_eq_Ici

private theorem Ici_inter_Ioi_zero_ae_eq (s : ℝ) :
    Ici s ∩ Ioi 0 =ᵐ[(volume : Measure ℝ)] Ioi (max s 0) := by
  by_cases hs : s ≤ 0
  · rw [max_eq_right hs,inter_eq_right.mpr (show Ioi 0 ⊆ Ici s from fun _ hx ↦ hs.trans hx.le)]
  · have hs' := lt_of_not_ge hs
    rw [max_eq_left hs'.le,inter_eq_left.mpr (show Ici s ⊆ Ioi 0 from fun _ hx ↦ hs'.trans_le hx)]
    exact Ioi_ae_eq_Ici.symm

theorem withDensity_poissonRealSwitchWaitDensity_Ici_prod (s t : ℝ) :
    (volume.withDensity poissonRealSwitchWaitDensity) (Ici s ×ˢ Ici t) =
      ENNReal.ofReal (nearestAtomDistanceProbability (max s 0+max t 0)) := by
  let f (p : ℝ × ℝ) := poissonBackwardGapIntensityDensity (p.1+p.2)
  let A := Ici s ∩ Ioi 0
  let B := Ici t ∩ Ioi 0
  let Q := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  have hF : Measurable f :=
    measurable_poissonBackwardGapIntensityDensity.comp (measurable_fst.add measurable_snd)
  have hInd : (Ici s ×ˢ Ici t).indicator (Q.indicator f) = (A ×ˢ B).indicator f := by
    have hSet : (Ici s ×ˢ Ici t) ∩ Q = A ×ˢ B := by
      ext p
      change ((p.1 ∈ Ici s ∧ p.2 ∈ Ici t) ∧ (p.1 ∈ Ioi 0 ∧ p.2 ∈ Ioi 0)) ↔
        ((p.1 ∈ Ici s ∧ p.1 ∈ Ioi 0) ∧ (p.2 ∈ Ici t ∧ p.2 ∈ Ioi 0))
      tauto
    rw [← hSet]
    funext p
    by_cases h1 : p ∈ Ici s ×ˢ Ici t
    · rw [indicator_of_mem h1]
      by_cases h2 : p ∈ Q
      · rw [indicator_of_mem h2,indicator_of_mem (show p ∈ (Ici s ×ˢ Ici t) ∩ Q from ⟨h1,h2⟩)]
      · rw [indicator_of_notMem h2,indicator_of_notMem
          (show p ∉ (Ici s ×ˢ Ici t) ∩ Q from fun h ↦ h2 h.2)]
    · rw [indicator_of_notMem h1,indicator_of_notMem
        (show p ∉ (Ici s ×ˢ Ici t) ∩ Q from fun h ↦ h1 h.1)]
  have hA : MeasurableSet A := measurableSet_Ici.inter measurableSet_Ioi
  have hB : MeasurableSet B := measurableSet_Ici.inter measurableSet_Ioi
  rw [withDensity_apply _ (measurableSet_Ici.prod measurableSet_Ici),
    ← lintegral_indicator (measurableSet_Ici.prod measurableSet_Ici)]
  change (∫⁻ p, ((Ici s ×ˢ Ici t).indicator (Q.indicator f)) p) = _
  rw [hInd,lintegral_indicator (hA.prod hB),Measure.volume_eq_prod,
    Measure.restrict_congr_set (Measure.set_prod_ae_eq (Ici_inter_Ioi_zero_ae_eq s)
      (Ici_inter_Ioi_zero_ae_eq t)),← Measure.prod_restrict,lintegral_prod _ hF.aemeasurable]
  have hInner (x : ℝ) : (∫⁻ y in Ioi (max t 0), f (x,y)) =
      poissonBackwardGapRealIntensity (Ioi (x+max t 0)) := by
    change (∫⁻ y in Ioi (max t 0), poissonBackwardGapIntensityDensity (x+y)) = _
    rw [lintegral_Ioi_comp_add_left x _ measurable_poissonBackwardGapIntensityDensity,
      ← withDensity_apply _ measurableSet_Ioi,← poissonBackwardGapRealIntensity_eq_withDensity]
  simp_rw [hInner]
  exact lintegral_Ioi_poissonBackwardGapRealIntensity_tail (le_max_right _ _) (le_max_right _ _)

theorem poissonRealSwitchWaitLaw_Ici_prod (a s t : ℝ) :
    poissonRealSwitchWaitLaw a (Ici s ×ˢ Ici t) =
      ENNReal.ofReal (nearestAtomDistanceProbability (max s 0+max t 0)) := by
  rw [poissonRealSwitchWaitLaw,Measure.map_apply (measurable_poissonRealSwitchWaitPair a)
    (measurableSet_Ici.prod measurableSet_Ici)]
  have hCompare (b : ℝ) {g : ℝ≥0∞} (hg : g < ∞) :
      b ≤ g.toReal ↔ ENNReal.ofReal (max b 0) ≤ g := by
    rw [← ENNReal.ofReal_toReal hg.ne,ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    simp only [max_le_iff,ENNReal.toReal_ofReal ENNReal.toReal_nonneg,and_iff_left ENNReal.toReal_nonneg]
  have hEq : poissonRealSwitchWaitPair a ⁻¹' (Ici s ×ˢ Ici t) =ᵐ[law]
      {p | ENNReal.ofReal (max s 0) ≤ backwardSwitchWait a p ∧
        ENNReal.ofReal (max t 0) ≤ forwardSwitchWait a p} := by
    filter_upwards [ae_backwardSwitchWait_lt_top a,ae_forwardSwitchWait_lt_top a] with p hB hF
    apply propext
    exact and_congr (hCompare s hB) (hCompare t hF)
  rw [measure_congr hEq,← ofReal_measureReal,
    real_law_backward_forwardSwitchWait_survival a (le_max_right _ _) (le_max_right _ _)]

theorem poissonRealSwitchWaitLaw_eq_withDensity (a : ℝ) :
    poissonRealSwitchWaitLaw a = volume.withDensity poissonRealSwitchWaitDensity := by
  let C := range (Ici : ℝ → Set ℝ)
  let B (n : ℕ) := Ici (-(n:ℝ))
  have hMem n : B n ∈ C := ⟨-(n:ℝ),rfl⟩
  have hSpan : IsCountablySpanning C := ⟨B,hMem,by
    ext x
    simp only [B,mem_iUnion,mem_univ,iff_true,mem_Ici]
    obtain ⟨n,hn⟩ := exists_nat_gt (-x)
    exact ⟨n,by linarith⟩⟩
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) := by
    have hBorel : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
    exact (borel_eq_generateFrom_Ici ℝ).symm.trans hBorel.symm
  have hGen := generateFrom_eq_prod hC hC hSpan hSpan
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n ↦ B n ×ˢ B n) hGen.symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n ↦ ⟨B n,hMem n,B n,hMem n,rfl⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  · ext p
    simp only [B,mem_iUnion,mem_univ,iff_true,mem_prod,mem_Ici]
    obtain ⟨n,hn⟩ := exists_nat_gt (max (-p.1) (-p.2))
    exact ⟨n,by linarith [(le_max_left (-p.1) (-p.2)).trans_lt hn],
      by linarith [(le_max_right (-p.1) (-p.2)).trans_lt hn]⟩
  · rintro _ ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,rfl⟩
    rw [poissonRealSwitchWaitLaw_Ici_prod,withDensity_poissonRealSwitchWaitDensity_Ici_prod]

end PlanarPoissonSample

end NHBandPoisson
