module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

/-! The total variation bound for a finite product is the sum of
the coordinate bounds. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators symmDiff

namespace NHBandPoisson

private theorem real_prod_apply_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (η : Measure β) [IsProbabilityMeasure η]
    {T : Set (α×β)} (hT : MeasurableSet T) :
    (μ.prod η).real T=∫ y,μ.real ((fun x ↦ (x,y)) ⁻¹' T) ∂η := by
  change (μ.prod η T).toReal=_
  rw [Measure.prod_apply_symm hT]
  exact (integral_toReal (measurable_measure_prodMk_right hT).aemeasurable
    (ae_of_all _ fun y ↦ measure_lt_top μ _)).symm

theorem abs_prod_measureReal_sub_le_of_same_snd {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (η : Measure β) [IsProbabilityMeasure η] {d : ℝ}
    (h : ∀ S : Set α,MeasurableSet S → |μ.real S-ν.real S|≤d)
    {T : Set (α×β)} (hT : MeasurableSet T) :
    |(μ.prod η).real T-(ν.prod η).real T|≤d := by
  let F (m : Measure α) (y : β) := m.real ((fun x ↦ (x,y)) ⁻¹' T)
  have hI (m : Measure α) [IsProbabilityMeasure m] : Integrable (F m) η := by
    have hM : Measurable (F m) := (measurable_measure_prodMk_right hT).ennreal_toReal
    apply Integrable.of_bound hM.aestronglyMeasurable 1
    apply ae_of_all
    intro y
    have hN : 0≤F m y := measureReal_nonneg
    rw [Real.norm_of_nonneg hN]
    exact measureReal_le_one
  rw [real_prod_apply_symm μ η hT,real_prod_apply_symm ν η hT]
  change |(∫ y,F μ y ∂η)-(∫ y,F ν y ∂η)|≤d
  rw [← integral_sub (hI μ) (hI ν),← Real.norm_eq_abs]
  have he : (∫ _ : β,d ∂η)=d := by simp [integral_const,measureReal_def]
  rw [← he]
  apply norm_integral_le_of_norm_le (integrable_const d)
  apply ae_of_all
  intro y
  change ‖F μ y-F ν y‖≤d
  rw [Real.norm_eq_abs]
  exact h _ (hT.preimage (measurable_id.prodMk measurable_const))

theorem abs_prod_measureReal_sub_le_of_same_fst {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (η : Measure α) [IsProbabilityMeasure η]
    (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d : ℝ}
    (h : ∀ S : Set β,MeasurableSet S → |μ.real S-ν.real S|≤d)
    {T : Set (α×β)} (hT : MeasurableSet T) :
    |(η.prod μ).real T-(η.prod ν).real T|≤d := by
  change |(η.prod μ T).toReal-(η.prod ν T).toReal|≤d
  rw [← Measure.prod_swap (μ:=μ) (ν:=η),← Measure.prod_swap (μ:=ν) (ν:=η),
    Measure.map_apply measurable_swap hT,Measure.map_apply measurable_swap hT]
  exact abs_prod_measureReal_sub_le_of_same_snd μ ν η h (measurable_swap hT)

private theorem abs_pi_measureReal_sub_le_sum_fin (n : ℕ) {α : Fin n→Type*}
    [∀ i,MeasurableSpace (α i)]
    (μ ν : ∀ i,Measure (α i)) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    (d : Fin n→ℝ)
    (h : ∀ i,∀ S : Set (α i),MeasurableSet S → |(μ i).real S-(ν i).real S|≤d i)
    {T : Set (∀ i,α i)} (hT : MeasurableSet T) :
    |(Measure.pi μ).real T-(Measure.pi ν).real T|≤∑ i,d i := by
  induction n with
  | zero =>
    have he : μ=ν := funext (fun i ↦ Fin.elim0 i)
    rw [he,sub_self,abs_zero]
    exact le_of_eq (Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i)).symm
  | succ n ih =>
    let i : Fin (n+1) := 0
    let μ' := Measure.pi (fun j : Fin n ↦ μ (i.succAbove j))
    let ν' := Measure.pi (fun j : Fin n ↦ ν (i.succAbove j))
    let e := MeasurableEquiv.piFinSuccAbove α i
    let S := e.symm ⁻¹' T
    have hS : MeasurableSet S := e.symm.measurable hT
    have hm : (Measure.pi μ).real T=((μ i).prod μ').real S := by
      have hMP := (measurePreserving_piFinSuccAbove μ i).symm e
      exact congrArg ENNReal.toReal (hMP.measure_preimage hT.nullMeasurableSet).symm
    have hn : (Measure.pi ν).real T=((ν i).prod ν').real S := by
      have hMP := (measurePreserving_piFinSuccAbove ν i).symm e
      exact congrArg ENNReal.toReal (hMP.measure_preimage hT.nullMeasurableSet).symm
    have hTail (U : Set (∀ j : Fin n,α (i.succAbove j))) (hU : MeasurableSet U) :
        |μ'.real U-ν'.real U|≤∑ j,d (i.succAbove j) :=
      ih (fun j ↦ μ (i.succAbove j)) (fun j ↦ ν (i.succAbove j))
        (fun j ↦ d (i.succAbove j)) (fun j ↦ h (i.succAbove j)) hU
    rw [hm,hn,i.sum_univ_succAbove]
    exact (abs_sub_le _ (((ν i).prod μ').real S) _).trans (add_le_add
      (abs_prod_measureReal_sub_le_of_same_snd (μ i) (ν i) μ' (h i) hS)
      (abs_prod_measureReal_sub_le_of_same_fst (ν i) μ' ν' hTail hS))

theorem abs_pi_measureReal_sub_le_sum {I : Type*} [Fintype I] {α : I→Type*}
    [∀ i,MeasurableSpace (α i)]
    (μ ν : ∀ i,Measure (α i)) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    (d : I→ℝ)
    (h : ∀ i,∀ S : Set (α i),MeasurableSet S → |(μ i).real S-(ν i).real S|≤d i)
    {T : Set (∀ i,α i)} (hT : MeasurableSet T) :
    |(Measure.pi μ).real T-(Measure.pi ν).real T|≤∑ i,d i := by
  let f := (Fintype.equivFin I).symm
  let e := MeasurableEquiv.piCongrLeft α f
  let S := e ⁻¹' T
  have hS : MeasurableSet S := e.measurable hT
  have hM : (Measure.pi (fun j ↦ μ (f j))).real S=(Measure.pi μ).real T :=
    congrArg ENNReal.toReal ((measurePreserving_piCongrLeft μ f).measure_preimage hT.nullMeasurableSet)
  have hN : (Measure.pi (fun j ↦ ν (f j))).real S=(Measure.pi ν).real T :=
    congrArg ENNReal.toReal ((measurePreserving_piCongrLeft ν f).measure_preimage hT.nullMeasurableSet)
  have hFin := abs_pi_measureReal_sub_le_sum_fin (Fintype.card I) (fun j ↦ μ (f j)) (fun j ↦ ν (f j))
    (fun j ↦ d (f j)) (fun j ↦ h (f j)) hS
  rw [hM,hN,f.sum_comp d] at hFin
  exact hFin

theorem abs_measureReal_map_sub_le_of_agree_outside
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω→X} (hf : Measurable f) (hg : Measurable g)
    {T : Set X} (hT : MeasurableSet T) {B : Set Ω}
    (hAgree : ∀ x∉B,f x=g x) :
    |(μ.map f).real T-(μ.map g).real T|≤μ.real B := by
  rw [measureReal_def,measureReal_def,Measure.map_apply hf hT,Measure.map_apply hg hT]
  apply (abs_measureReal_sub_le_measureReal_symmDiff (hf hT).nullMeasurableSet
    (hg hT).nullMeasurableSet).trans
  refine measureReal_mono ?_ (measure_ne_top μ B)
  intro x hx
  by_contra h
  rw [Set.mem_symmDiff,Set.mem_preimage,Set.mem_preimage,hAgree x h] at hx
  exact hx.elim (fun h' ↦ h'.2 h'.1) (fun h' ↦ h'.2 h'.1)

theorem measureReal_natDisagreement_le_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω→ℕ} (hf : Measurable f) (hg : Measurable g)
    (hI : Integrable (fun x ↦ |(f x:ℝ)-(g x:ℝ)|) μ) :
    μ.real {x | f x≠g x}≤∫ x,|(f x:ℝ)-(g x:ℝ)| ∂μ := by
  let T := {x | f x≠g x}
  have hT : MeasurableSet T := (measurableSet_eq_fun hf hg).compl
  rw [← integral_indicator_one hT]
  have hTI : Integrable (T.indicator (1:Ω→ℝ)) μ :=
    (integrable_const _).indicator hT
  apply integral_mono hTI hI
  intro x
  by_cases hx : x∈T
  · rw [Set.indicator_of_mem hx,Pi.one_apply]
    change (1:ℝ)≤|(f x:ℝ)-(g x:ℝ)|
    rcases lt_or_gt_of_ne hx with h | h
    · have h₁ : (f x:ℝ)+1≤g x := by exact_mod_cast Nat.succ_le_iff.mpr h
      have h₂ : (f x:ℝ)-(g x:ℝ)≤0 := by linarith
      rw [abs_of_nonpos h₂]
      linarith
    · have h₁ : (g x:ℝ)+1≤f x := by exact_mod_cast Nat.succ_le_iff.mpr h
      have h₂ : 0≤(f x:ℝ)-(g x:ℝ) := by linarith
      rw [abs_of_nonneg h₂]
      linarith
  · rw [Set.indicator_of_notMem hx]
    exact abs_nonneg _

theorem abs_measureReal_map_countVector_sub_le_sum
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω→I→ℕ} (hf : Measurable f) (hg : Measurable g)
    (hI : ∀ i,Integrable (fun x ↦ |(f x i:ℝ)-(g x i:ℝ)|) μ)
    {T : Set (I→ℕ)} (hT : MeasurableSet T) :
    |(μ.map f).real T-(μ.map g).real T|≤∑ i,∫ x,|(f x i:ℝ)-(g x i:ℝ)| ∂μ := by
  let D (i : I) : Set Ω := {x | f x i≠g x i}
  let B : Set Ω := ⋃ i,D i
  have he (x : Ω) (hx : x∉B) : f x=g x := by
    funext i
    by_contra h
    exact hx (mem_iUnion.mpr ⟨i,h⟩)
  refine (abs_measureReal_map_sub_le_of_agree_outside μ hf hg hT he).trans
    ((measureReal_iUnion_fintype_le D).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  exact measureReal_natDisagreement_le_integral_abs μ ((measurable_pi_apply i).comp hf)
    ((measurable_pi_apply i).comp hg) (hI i)

end NHBandPoisson
