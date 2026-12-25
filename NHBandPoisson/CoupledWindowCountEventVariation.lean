module

public import NHBandPoisson.SmoothedSetCountComparison
public import NHBandPoisson.FiniteWindowMeanIntensity

/-! One boundary layer suffices for the probability that any count
changes in a family of windows. The family may overlap. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson

private theorem finitePointWindowCount_real_eq_sum {I : Type*} [Fintype I] (x : I→ℂ) (B : Set ℂ) :
    (finitePointWindowCount x B:ℝ)=∑ j,B.indicator (fun _ : ℂ ↦ (1:ℝ)) (x j) := by
  classical
  rw [finitePointWindowCount,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : x j∈B <;> simp [hj]

private theorem one_le_sum_indicator_of_mem {I : Type*} [Fintype I]
    (X : I→ℂ) {T : Set ℂ} {i : I} (hi : X i∈T) :
    1≤∑ j,T.indicator (fun _ : ℂ ↦ (1:ℝ)) (X j) := by
  classical
  calc
    _=T.indicator (fun _ : ℂ ↦ (1:ℝ)) (X i) := (Set.indicator_of_mem hi _).symm
    _≤_ := Finset.single_le_sum (fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) (X j))
      (Finset.mem_univ i)

set_option maxHeartbeats 1850000 in
/-- The count vectors agree except on an event controlled by the
expected count in the common boundary layer and one disk integral. -/
theorem abs_windowCountVectorLaw_sub_le_of_diskComparison
    {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] [Fintype K]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→I→ℂ} {Y : Ω→J→ℂ} (hX : Measurable X) (hY : Measurable Y)
    {B : K→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    {U T : Set ℂ} (hU : MeasurableSet U) (hT : MeasurableSet T)
    (hUFin : volume U≠∞) (hSub : ∀ i,B i⊆U)
    {r Δ : ℝ} (hr : 0<r) (hConst : ∀ i w,w∉T → ∀ z∈ball w r,z∈B i ↔ w∈B i)
    (hDiff : ∀ z∈U,(∫ p,|configurationDiskCount (X p) z r-configurationDiskCount (Y p) z r| ∂μ)≤Δ)
    (S : Set (K→ℕ)) :
    |(μ.map (fun p i ↦ finitePointWindowCount (X p) (B i))).real S-
      (μ.map (fun p i ↦ finitePointWindowCount (Y p) (B i))).real S|≤
        (∫ p,(∑ i,T.indicator (fun _ : ℂ ↦ (1:ℝ)) (X p i))+
          (∑ j,T.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y p j)) ∂μ)+
        (Real.pi*r^2)⁻¹*(volume.real U*Δ) := by
  let F (p : Ω) (i : K) := finitePointWindowCount (X p) (B i)
  let G (p : Ω) (i : K) := finitePointWindowCount (Y p) (B i)
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_finitePointWindowCount hX (hB i)
  have hG : Measurable G := Measurable.of_eval fun i ↦ measurable_finitePointWindowCount hY (hB i)
  let E := {p | F p≠G p}
  have hE : MeasurableSet E := (measurableSet_eq_fun hF hG).compl
  refine (abs_measureReal_map_sub_le_of_agree_outside μ hF hG S.to_countable.measurableSet
    (B:=E) (fun p hp ↦ not_not.mp hp)).trans ?_
  let f := U.indicator (fun _ : ℂ ↦ (1:ℝ))
  let g := T.indicator (fun _ : ℂ ↦ (1:ℝ))
  let k := (Real.pi*r^2)⁻¹
  let D (p : Ω × ℂ) := |configurationDiskCount (X p.1) p.2 r-configurationDiskCount (Y p.1) p.2 r|
  let H (p : Ω × ℂ) := f p.2*D p
  let Z (p : Ω) := (∑ i,g (X p i))+(∑ j,g (Y p j))
  have hk : 0≤k := by unfold k; positivity
  have hf : Integrable f := (integrableOn_const (C:=(1:ℝ)) hUFin).integrable_indicator hU
  have hf₀ (z : ℂ) : 0≤f z := indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hg₀ (z : ℂ) : 0≤g z := indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hg₁ (z : ℂ) : g z≤1 := by by_cases hz : z∈T <;> simp [g,hz]
  have hZ₀ (p : Ω) : 0≤Z p := add_nonneg (Finset.sum_nonneg fun i _ ↦ hg₀ (X p i))
    (Finset.sum_nonneg fun j _ ↦ hg₀ (Y p j))
  have hZI : Integrable Z μ :=
    (integrable_configurationTest_sum μ hX (measurable_const.indicator hT) hg₀ hg₁).add
      (integrable_configurationTest_sum μ hY (measurable_const.indicator hT) hg₀ hg₁)
  have hD : Measurable D := continuous_abs.measurable.comp
    ((measurable_configurationDiskCount_joint X hX r).sub (measurable_configurationDiskCount_joint Y hY r))
  have hH : Measurable H := ((measurable_const.indicator hU).comp measurable_snd).mul hD
  have hH₀ (p : Ω × ℂ) : 0≤H p := mul_nonneg (hf₀ _) (abs_nonneg _)
  have hHi : Integrable H (μ.prod volume) := by
    apply (hf.mul_const ((Fintype.card I:ℝ)+(Fintype.card J:ℝ))).comp_snd μ
      |>.mono' hH.aestronglyMeasurable
    apply ae_of_all
    intro p
    rw [Real.norm_of_nonneg (hH₀ p)]
    apply mul_le_mul_of_nonneg_left _ (hf₀ _)
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (configurationDiskCount_nonneg _ _ _)]; exact configurationDiskCount_le_card _ _ _)
      (by rw [abs_of_nonneg (configurationDiskCount_nonneg _ _ _)]; exact configurationDiskCount_le_card _ _ _))
  have hHbound : (∫ p,H p ∂μ.prod volume)≤volume.real U*Δ := by
    rw [integral_prod_symm _ hHi,← integral_indicator_one hU,← integral_mul_const]
    apply integral_mono hHi.integral_prod_right (hf.mul_const _)
    intro z
    change (∫ p,f z*D (p,z) ∂μ)≤f z*Δ
    rw [integral_const_mul]
    by_cases hz : z∈U
    · exact mul_le_mul_of_nonneg_left (hDiff z hz) (hf₀ _)
    · simp [f,hz]
  have hPoint : ∀ᵐ p ∂μ,E.indicator (fun _ ↦ (1:ℝ)) p≤Z p+k*(∫ w,H (p,w)) := by
    filter_upwards [hHi.prod_right_ae] with p hHp
    have hInt₀ : 0≤∫ w,H (p,w) := integral_nonneg (fun w ↦ hH₀ (p,w))
    by_cases hp : p∈E
    · rw [Set.indicator_of_mem hp]
      by_cases hAway : (∀ i,X p i∉T) ∧ (∀ j,Y p j∉T)
      · have hNot : F p≠G p := hp
        have hi : ∃ i,F p i≠G p i := by
          by_contra! h
          exact hNot (funext h)
        obtain ⟨i,hi⟩ := hi
        have hOne : 1≤|(F p i:ℝ)-(G p i:ℝ)| := by
          rcases lt_or_gt_of_ne hi with hh | hh
          · have he : (F p i:ℝ)+1≤G p i := by exact_mod_cast Nat.succ_le_of_lt hh
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have he : (G p i:ℝ)+1≤F p i := by exact_mod_cast Nat.succ_le_of_lt hh
            rw [abs_of_nonneg (by linarith)]
            linarith
        let a := (B i).indicator (fun _ : ℂ ↦ (1:ℝ))
        have ha : Integrable a := (integrableOn_const (C:=(1:ℝ))
          (ne_top_of_le_ne_top hUFin (measure_mono (hSub i)))).integrable_indicator (hB i)
        have hEqX : (F p i:ℝ)=∑ j,diskSmoothedTest a r (X p j) := by
          rw [finitePointWindowCount_real_eq_sum]
          exact Finset.sum_congr rfl fun j _ ↦
            (diskSmoothedTest_indicator_eq_of_constant (B i) hr _ (hConst i _ (hAway.1 j))).symm
        have hEqY : (G p i:ℝ)=∑ j,diskSmoothedTest a r (Y p j) := by
          rw [finitePointWindowCount_real_eq_sum]
          exact Finset.sum_congr rfl fun j _ ↦
            (diskSmoothedTest_indicator_eq_of_constant (B i) hr _ (hConst i _ (hAway.2 j))).symm
        have hGap := abs_sum_diskSmoothed_sub_le (X p) (Y p) a ha hr
        rw [← hEqX,← hEqY] at hGap
        have hDom : (∫ w,|a w| * D (p,w))≤∫ w,H (p,w) := by
          apply integral_mono_of_nonneg (ae_of_all _ fun w ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hHp
          apply ae_of_all
          intro w
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          by_cases hw : w∈B i
          · simp [a,f,hw,hSub i hw]
          · simp only [a,Set.indicator_of_notMem hw,abs_zero]
            exact hf₀ w
        exact ((hOne.trans hGap).trans (mul_le_mul_of_nonneg_left hDom hk)).trans
          (le_add_of_nonneg_left (hZ₀ p))
      · have hMissing := not_and_or.mp hAway
        push Not at hMissing
        obtain ⟨i,hi⟩ | ⟨j,hj⟩ := hMissing
        · exact ((one_le_sum_indicator_of_mem (X p) hi).trans
            (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hg₀ (Y p j)))).trans
            (le_add_of_nonneg_right (mul_nonneg hk hInt₀))
        · exact ((one_le_sum_indicator_of_mem (Y p) hj).trans
            (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hg₀ (X p i)))).trans
            (le_add_of_nonneg_right (mul_nonneg hk hInt₀))
    · rw [Set.indicator_of_notMem hp]
      exact add_nonneg (hZ₀ p) (mul_nonneg hk hInt₀)
  rw [← integral_indicator_one hE]
  calc
    _≤∫ p,Z p+k*(∫ w,H (p,w)) ∂μ :=
      integral_mono_ae ((integrable_const (μ:=μ) (1:ℝ)).indicator hE)
        (hZI.add (hHi.integral_prod_left.const_mul k)) hPoint
    _=(∫ p,Z p ∂μ)+k*(∫ p,H p ∂μ.prod volume) := by
      rw [integral_add hZI (hHi.integral_prod_left.const_mul k),integral_const_mul,integral_prod _ hHi]
    _≤_ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hHbound hk)

end NHBandPoisson
