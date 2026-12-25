module

public import NHBandPoisson.PoissonBorelWindowCountLimit

/-! Extend the Poisson joint Laplace formula to every finite family of
bounded Borel windows, including overlapping windows. -/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped ENNReal BigOperators symmDiff Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

private theorem eq_outside_of_symmDiff_subset {B D U : Set ℂ}
    (hSub : B∆D⊆U) {w : ℂ} (hw : w∉U) : w∈B ↔ w∈D := by
  classical
  refine ⟨fun hb ↦ ?_,fun hd ↦ ?_⟩
  · by_contra hd
    exact hw (hSub (Set.mem_symmDiff.mpr (Or.inl ⟨hb,hd⟩)))
  · by_contra hb
    exact hw (hSub (Set.mem_symmDiff.mpr (Or.inr ⟨hd,hb⟩)))

private theorem abs_integral_planarWindowLaplace_sub_le_area {B D : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hD : ∀ i,MeasurableSet (D i))
    (hBb : ∀ i,Bornology.IsBounded (B i)) (hDb : ∀ i,Bornology.IsBounded (D i))
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (hSub : ∀ i,B i∆D i⊆U) (t : I→ℝ) (ht : ∀ i,0≤t i) :
    |(∫ w,1-Real.exp (-planarWindowStep B t w))-
      (∫ w,1-Real.exp (-planarWindowStep D t w))|≤volume.real U := by
  let g (C : I→Set ℂ) (w : ℂ) := 1-Real.exp (-planarWindowStep C t w)
  have hBounds (C : I→Set ℂ) (w : ℂ) : 0≤g C w ∧ g C w≤1 := by
    have hStep : 0≤planarWindowStep C t w := by
      unfold planarWindowStep
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht i) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hStep)),
      sub_le_self _ (Real.exp_nonneg _)⟩
  have hFit (C : I→Set ℂ) (hC : ∀ i,MeasurableSet (C i)) (hCb : ∀ i,Bornology.IsBounded (C i)) :
      Integrable (g C) (volume : Measure ℂ) := by
    let K := ⋃ i,C i
    have hKm : MeasurableSet K := MeasurableSet.iUnion hC
    have hKb : Bornology.IsBounded K := Bornology.isBounded_iUnion.mpr hCb
    have hKf : (volume : Measure ℂ) K≠∞ := ne_top_of_le_ne_top
      hKb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
    have hStep : Measurable (planarWindowStep C t) := Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_const.indicator (hC i)).const_mul _
    have hMeas : Measurable (g C) :=
      measurable_const.sub (Real.continuous_exp.measurable.comp hStep.neg)
    have hI : Integrable (K.indicator (1:ℂ→ℝ)) (volume : Measure ℂ) :=
      (integrable_indicator_iff hKm).mpr (integrableOn_const hKf)
    refine hI.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (hBounds C w).1]
    by_cases hw : w∈K
    · rw [Set.indicator_of_mem hw,Pi.one_apply]
      exact (hBounds C w).2
    · rw [Set.indicator_of_notMem hw]
      have he : planarWindowStep C t w=0 := by
        unfold planarWindowStep
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Set.indicator_of_notMem (fun hi ↦ hw (mem_iUnion.mpr ⟨i,hi⟩)),mul_zero]
      simp only [g,he,neg_zero,Real.exp_zero,sub_self,le_rfl]
  have hUf : (volume : Measure ℂ) U≠∞ :=
    ne_top_of_le_ne_top hUb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  have hUI : Integrable (U.indicator (1:ℂ→ℝ)) (volume : Measure ℂ) :=
    (integrable_indicator_iff hU).mpr (integrableOn_const hUf)
  change |(∫ w,g B w)-(∫ w,g D w)|≤volume.real U
  rw [← integral_sub (hFit B hB hBb) (hFit D hD hDb),← Real.norm_eq_abs,
    ← integral_indicator_one hU]
  apply norm_integral_le_of_norm_le hUI
  apply ae_of_all
  intro w
  by_cases hw : w∈U
  · rw [Set.indicator_of_mem hw,Pi.one_apply,Real.norm_eq_abs,abs_le]
    have hb := hBounds B w
    have hd := hBounds D w
    exact ⟨by linarith,by linarith⟩
  · rw [Set.indicator_of_notMem hw]
    have he : planarWindowStep B t w=planarWindowStep D t w := by
      apply Finset.sum_congr rfl
      intro i _
      have hm := eq_outside_of_symmDiff_subset (hSub i) hw
      by_cases hb : w∈B i
      · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (hm.mp hb)]
      · rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem (fun hd ↦ hb (hm.mpr hd))]
    simp only [g,he,sub_self,norm_zero,le_rfl]

namespace PlanarPoissonSample

theorem integral_borelWindowCountVectorLaw_eq {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (t : I→ℝ) :
    (∫ k : I→ℕ,Real.exp (-(∑ i,t i*(k i:ℝ))) ∂borelWindowCountVectorLaw B)=
      ∫ x : State,Real.exp (-(∑ i,t i*(atoms x (B i)).toReal)) ∂law := by
  unfold borelWindowCountVectorLaw
  rw [integral_map (measurable_borelWindowCountVector hB).aemeasurable
    (Measurable.of_discrete : Measurable (fun k : I→ℕ ↦ Real.exp (-(∑ i,t i*(k i:ℝ))))).aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have he (i : I) : ((⌊(atoms x (B i)).toReal⌋₊:ℕ):ℝ)=(atoms x (B i)).toReal := by
    obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x (hB i) (hBb i)
    rw [hn,ENNReal.toReal_natCast,Nat.floor_natCast]
  simp only [he]

private theorem abs_integral_atoms_windowLaplace_sub_le_area {B D : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hD : ∀ i,MeasurableSet (D i))
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (hSub : ∀ i,B i∆D i⊆U) (t : I→ℝ) (ht : ∀ i,0≤t i) :
    |(∫ x : State,Real.exp (-(∑ i,t i*(atoms x (B i)).toReal)) ∂law)-
      (∫ x : State,Real.exp (-(∑ i,t i*(atoms x (D i)).toReal)) ∂law)|≤volume.real U := by
  let F (C : I→Set ℂ) (x : State) := Real.exp (-(∑ i,t i*(atoms x (C i)).toReal))
  have hBounds (C : I→Set ℂ) (x : State) : 0≤F C x ∧ F C x≤1 :=
    ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (ht i) ENNReal.toReal_nonneg))⟩
  have hFit (C : I→Set ℂ) (hC : ∀ i,MeasurableSet (C i)) : Integrable (F C) law := by
    have hSum : Measurable (fun x : State ↦ ∑ i,t i*(atoms x (C i)).toReal) :=
      Finset.measurable_fun_sum _ fun i _ ↦ (measurable_atoms_apply (hC i)).ennreal_toReal.const_mul _
    apply Integrable.of_bound (Real.continuous_exp.measurable.comp hSum.neg).aestronglyMeasurable 1
    apply ae_of_all
    intro x
    change ‖F C x‖≤1
    rw [Real.norm_of_nonneg (hBounds C x).1]
    exact (hBounds C x).2
  have hF : (volume : Measure ℂ) U≠∞ :=
    ne_top_of_le_ne_top hUb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  have hIntegral := lintegral_atoms_apply hU
  have hUI : Integrable (fun x : State ↦ (atoms x U).toReal) law :=
    integrable_toReal_of_lintegral_ne_top (measurable_atoms_apply hU).aemeasurable (hIntegral ▸ hF)
  have hFinite : ∀ᵐ x : State ∂law,atoms x U<∞ := by
    apply ae_of_all
    intro x
    obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x hU hUb
    rw [hn]
    exact ENNReal.natCast_lt_top _
  have hMean : (∫ x : State,(atoms x U).toReal ∂law)=volume.real U := by
    rw [integral_toReal (measurable_atoms_apply hU).aemeasurable hFinite,hIntegral]
    rfl
  change |(∫ x,F B x ∂law)-(∫ x,F D x ∂law)|≤_
  rw [← integral_sub (hFit B hB) (hFit D hD),← Real.norm_eq_abs,← hMean]
  apply norm_integral_le_of_norm_le hUI
  apply ae_of_all
  intro x
  obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x hU hUb
  by_cases hz : n=0
  · have hZero : atoms x U=0 := by rw [hn,hz,Nat.cast_zero]
    have he (i : I) : atoms x (B i)=atoms x (D i) :=
      measure_congr (measure_symmDiff_eq_zero_iff.mp (measure_mono_null (hSub i) hZero))
    simp only [F,he,sub_self,norm_zero,ENNReal.toReal_nonneg]
  · have hOne : (1:ℝ)≤n := by exact_mod_cast Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hz)
    rw [hn,ENNReal.toReal_natCast]
    refine le_trans ?_ hOne
    rw [Real.norm_eq_abs,abs_le]
    have hb := hBounds B x
    have hd := hBounds D x
    exact ⟨by linarith,by linarith⟩

theorem integral_borelWindowCountVectorLaw_laplace {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (t : I→ℝ) (ht : ∀ i,0≤t i) :
    (∫ k : I→ℕ,Real.exp (-(∑ i,t i*(k i:ℝ))) ∂borelWindowCountVectorLaw B)=
      unitPlanarPoissonLaplace (planarWindowStep B t) := by
  rw [integral_borelWindowCountVectorLaw_eq hB hBb]
  let F (D : I→Set ℂ) := ∫ x : State,Real.exp (-(∑ i,t i*(atoms x (D i)).toReal)) ∂law
  let J (D : I→Set ℂ) := ∫ w,1-Real.exp (-planarWindowStep D t w)
  change F B=Real.exp (-J B)
  by_contra hBad
  let ε := dist (F B) (Real.exp (-J B))
  have hε : 0<ε := dist_pos.mpr hBad
  have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) (J B) := (Real.continuous_exp.comp continuous_neg).continuousAt
  obtain ⟨η,hη,hClose⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  let τ := min η (ε/2)
  have hτ : 0<τ := lt_min hη (by positivity)
  obtain ⟨R,_,hRange⟩ := (Bornology.isBounded_iUnion.mpr hBb).subset_ball_lt 0 (0:ℂ)
  have hSub (i : I) : B i⊆ball (0:ℂ) R := (subset_iUnion B i).trans hRange
  obtain ⟨D,hD,_,_,hSmall⟩ := exists_windowFamily_compactApproximation hB hSub hτ
  let U := ⋃ i,B i∆D i
  have hDm (i : I) : MeasurableSet (D i) := (hD i).measurableSet
  have hDb (i : I) : Bornology.IsBounded (D i) := (hD i).isBounded
  have hU : MeasurableSet U := MeasurableSet.iUnion fun i ↦ (hB i).symmDiff (hDm i)
  have hUb : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr fun i ↦
    ((hBb i).union (hDb i)).subset symmDiff_subset_union
  have hIn (i : I) : B i∆D i⊆U := subset_iUnion (fun i ↦ B i∆D i) i
  have hLD : dist (F B) (F D)<ε/2 := by
    rw [Real.dist_eq]
    exact ((abs_integral_atoms_windowLaplace_sub_le_area hB hDm hU hUb hIn t ht).trans_lt hSmall).trans_le
      (min_le_right _ _)
  have hRD : dist (Real.exp (-J D)) (Real.exp (-J B))<ε/2 := by
    apply hClose
    rw [dist_comm,Real.dist_eq]
    exact ((abs_integral_planarWindowLaplace_sub_le_area hB hDm hBb hDb hU hUb hIn t ht).trans_lt
      hSmall).trans_le (min_le_left _ _)
  have hExact : F D=Real.exp (-J D) := by
    have hL := integral_unitPlanarPoissonLaw_windowLaplace hD t ht
    change (∫ p : PlanarVagueMeasure,Real.exp (-(∑ i,t i*p.measure.real (D i))) ∂
      law.map configuration)=Real.exp (-J D) at hL
    have hMeas : Measurable (fun p : PlanarVagueMeasure ↦
        Real.exp (-(∑ i,t i*p.measure.real (D i)))) :=
      Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ (fun i _ ↦
        (PlanarVagueMeasure.measurable_compactWindowMass (hD i)).const_mul _)).neg
    rw [integral_map continuous_configuration.measurable.aemeasurable hMeas.aestronglyMeasurable] at hL
    exact hL
  have hTri := dist_triangle (F B) (F D) (Real.exp (-J B))
  rw [hExact] at hTri hLD
  change ε≤_ at hTri
  linarith

end PlanarPoissonSample

end NHBandPoisson
