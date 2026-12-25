module

public import NHBandPoisson.MaskedWindowStates

/-! Keeping a measurable subset of finite labels gives a measurable
configuration on the full plane and agrees with the window readout. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace NHBandPoisson

open FinitePlanarPoisson

def selectedMarkIndices {J : Type*} [Fintype J] (keep : J→Prop) : Finset J :=
  Finset.univ.filter keep

def markedPlanarConfiguration {J : Type*} [Fintype J] (x : J→ℂ) (keep : J→Prop) : PlanarVagueMeasure :=
  PlanarVagueMeasure.ofFinite (fun j : ↥(selectedMarkIndices keep) ↦ x j.val)

theorem measurable_markedPlanarConfiguration {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {x : Ω→J→ℂ} (hx : Measurable x) {keep : Ω→J→Prop}
    (hK : ∀ j,MeasurableSet {A : Ω | keep A j}) :
    Measurable (fun A ↦ markedPlanarConfiguration (x A) (keep A)) := by
  classical
  intro T hT
  let f (s : Finset J) (A : Ω) := PlanarVagueMeasure.ofFinite (fun j : ↥s ↦ x A j.val)
  have hf s : Measurable (f s) := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (Measurable.of_eval fun j ↦ (measurable_pi_apply j.val).comp hx)
  have hSel (s : Finset J) : MeasurableSet {A : Ω | selectedMarkIndices (keep A)=s} := by
    have he : {A : Ω | selectedMarkIndices (keep A)=s}=
        ⋂ j : J,{A : Ω | keep A j ↔ j∈s} := by
      ext A
      simp only [mem_ofPred_eq,mem_iInter,Finset.ext_iff,selectedMarkIndices,Finset.mem_filter,
        Finset.mem_univ,true_and]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j∈s
    · simpa only [hj,iff_true] using hK j
    · rw [show {A : Ω | keep A j ↔ j∈s}=({A : Ω | keep A j})ᶜ by ext A; simp [hj]]
      exact (hK j).compl
  have hPre : (fun A : Ω ↦ markedPlanarConfiguration (x A) (keep A)) ⁻¹' T=
      ⋃ s : Finset J,{A : Ω | selectedMarkIndices (keep A)=s}∩(f s ⁻¹' T) := by
    ext A
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,markedPlanarConfiguration]
    constructor
    · intro h
      exact ⟨selectedMarkIndices (keep A),rfl,h⟩
    · rintro ⟨s,hs,h⟩
      subst s
      exact h
  rw [hPre]
  exact MeasurableSet.iUnion fun s ↦ (hSel s).inter (hf s hT)

theorem restrict_markedPlanarConfiguration_eq_windowState
    {J : Type*} [Fintype J] {B : Set ℂ} (hB : MeasurableSet B)
    {a : ℂ} (ha : a∉B) (x : J→ℂ) (keep : J→Prop) :
    (markedPlanarConfiguration x keep).restrict B=
      configuration (windowState B (maskedPositions x a keep)) := by
  apply PlanarVagueMeasure.ext_measure
  apply Measure.ext
  intro D hD
  rw [measure_configuration_maskedWindowState hB hD ha]
  change ((∑ j : ↥(selectedMarkIndices keep),Measure.dirac (x j.val)).restrict B) D=_
  rw [Measure.restrict_apply hD,Measure.finsetSum_apply,
    Finset.sum_coe_sort (selectedMarkIndices keep) (fun j : J ↦ Measure.dirac (x j) (D∩B))]
  unfold selectedMarkIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.dirac_apply' _ (hD.inter hB)]
  by_cases hj : keep j <;> simp [hj,indicator]

end NHBandPoisson
