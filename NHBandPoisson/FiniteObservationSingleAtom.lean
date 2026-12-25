module

public import NHBandPoisson.FiniteObservationAtoms
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! A measurable readout of the single atom of a finite point measure. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace NHBandPoisson.FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T1Space X]

def singleAtom (x : X) : FiniteBorelObservation X :=
  ⟨⟨Measure.dirac x,inferInstance⟩⟩

theorem continuous_singleAtom : Continuous (singleAtom (X := X)) := by
  have h := (continuous_ofAtoms (X := X) ({()} : Finset Unit)).comp
    (continuous_pi fun _ : Unit ↦ continuous_id)
  convert h using 1
  funext x
  apply isEmbedding_finiteMeasure.injective
  apply FiniteMeasure.toMeasure_injective
  change Measure.dirac x = ∑ i ∈ ({()} : Finset Unit), Measure.dirac x
  simp

omit [T1Space X] in
theorem isEmbedding_singleAtom [T0Space X] [CompletelyRegularSpace X] :
    IsEmbedding (singleAtom (X := X)) := by
  have h : IsEmbedding (finiteMeasure ∘ singleAtom (X := X)) :=
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).comp isEmbedding_diracProba
  exact ⟨isEmbedding_finiteMeasure.isInducing.of_comp_iff.mp h.isInducing,
    fun _ _ he ↦ h.injective (congrArg finiteMeasure he)⟩

theorem injective_singleAtom : Injective (singleAtom (X := X)) := by
  intro x y h
  have hMeasure := congrArg (fun M : FiniteBorelObservation X ↦ (M.finiteMeasure : Measure X)) h
  change Measure.dirac x = Measure.dirac y at hMeasure
  have hP : diracProba x = diracProba y := ProbabilityMeasure.toMeasure_injective hMeasure
  exact injective_diracProba hP

def singleAtomReadout (x₀ : X) : FiniteBorelObservation X → X :=
  Function.extend singleAtom id (fun _ ↦ x₀)

theorem measurable_singleAtomReadout [PolishSpace X] (x₀ : X) :
    Measurable (singleAtomReadout x₀) :=
  (continuous_singleAtom.measurableEmbedding injective_singleAtom).measurable_extend
    measurable_id measurable_const

@[simp] theorem singleAtomReadout_singleAtom (x₀ x : X) : singleAtomReadout x₀ (singleAtom x) = x :=
  injective_singleAtom.extend_apply id (fun _ ↦ x₀) x

@[simp] theorem singleAtom_mass (x : X) : (singleAtom x).finiteMeasure.mass = 1 := by
  exact (diracProba x).mass_toFiniteMeasure

theorem singleAtomReadout_eq_default_of_mass_ne_one (x₀ : X) {M : FiniteBorelObservation X}
    (h : M.finiteMeasure.mass ≠ 1) : singleAtomReadout x₀ M = x₀ :=
  Function.extend_apply' _ _ M (fun ⟨x,hx⟩ ↦ h (hx ▸ singleAtom_mass x))

theorem tendsto_singleAtomReadout_of_eventually_mass_eq [CompletelyRegularSpace X]
    {ι : Type*} {l : Filter ι} {M : ι → FiniteBorelObservation X} {N : FiniteBorelObservation X}
    (x₀ : X) (hM : Tendsto M l (𝓝 N))
    (hMass : ∀ᶠ i in l, (M i).finiteMeasure.mass = N.finiteMeasure.mass)
    (hDirac : ∀ i, (M i).finiteMeasure.mass = 1 → ∃ x, M i = singleAtom x)
    (hN : N.finiteMeasure.mass = 1 → ∃ x, N = singleAtom x) :
    Tendsto (singleAtomReadout x₀ ∘ M) l (𝓝 (singleAtomReadout x₀ N)) := by
  by_cases hOne : N.finiteMeasure.mass = 1
  · obtain ⟨x,hx⟩ := hN hOne
    apply isEmbedding_singleAtom.tendsto_nhds_iff.mpr
    rw [hx,singleAtomReadout_singleAtom]
    apply (hx ▸ hM).congr'
    filter_upwards [hMass] with i hi
    obtain ⟨y,hy⟩ := hDirac i (hi.trans hOne)
    simp only [Function.comp_apply,hy,singleAtomReadout_singleAtom]
  · rw [singleAtomReadout_eq_default_of_mass_ne_one x₀ hOne]
    apply tendsto_const_nhds.congr'
    filter_upwards [hMass] with i hi
    exact (singleAtomReadout_eq_default_of_mass_ne_one x₀ (hi.trans_ne hOne)).symm

omit [T1Space X] in
theorem ofAtoms_singleton_eq_singleAtom {I : Type*} (i : I) (x : I → X) :
    ofAtoms {i} x = singleAtom (x i) := by
  apply isEmbedding_finiteMeasure.injective
  apply FiniteMeasure.toMeasure_injective
  change (∑ j ∈ ({i} : Finset I), Measure.dirac (x j)) = Measure.dirac (x i)
  simp

omit [TopologicalSpace X] [BorelSpace X] [T1Space X] in
theorem ofAtoms_mass {I : Type*} (S : Finset I) (x : I → X) :
    (ofAtoms S x).finiteMeasure.mass = (S.card : ℝ≥0) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,ofAtoms_measure_eq_atomCount S x MeasurableSet.univ]
  simp only [atomCount,Set.mem_univ,Finset.filter_true,ENNReal.coe_natCast]

end NHBandPoisson.FiniteBorelObservation
