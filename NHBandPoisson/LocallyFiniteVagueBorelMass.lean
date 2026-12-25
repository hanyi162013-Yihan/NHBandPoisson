module

public import NHBandPoisson.LocallyFiniteVagueWindowContinuity
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Evaluation on a bounded Borel set is measurable for the vague
configuration space. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped CompactlySupported
open scoped ENNReal

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [PseudoMetrizableSpace X]

theorem measurable_restrict_compact {K : Set X} (hK : IsCompact K) :
    Measurable (fun p : LocallyFiniteBorelObservation X ↦ p.measure.restrict K) := by
  let : ∀ p : LocallyFiniteBorelObservation X, IsFiniteMeasure (p.measure.restrict K) := fun p ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hGen : (inferInstance : MeasurableSpace X)=MeasurableSpace.generateFrom {S : Set X | IsClosed S} :=
    (BorelSpace.measurable_eq (α:=X)).trans (borel_eq_generateFrom_isClosed (α:=X))
  apply Measurable.measure_of_isPiSystem hGen isPiSystem_isClosed
  · intro S hS
    have hClosed : IsClosed S := hS
    have hCompact : IsCompact (S∩K) := hK.inter_left hClosed
    have he (p : LocallyFiniteBorelObservation X) : p.measure.restrict K S=ENNReal.ofReal (p.measure.real (S∩K)) := by
      rw [Measure.restrict_apply hClosed.measurableSet,measureReal_def,
        ENNReal.ofReal_toReal hCompact.measure_lt_top.ne]
    simp_rw [he]
    exact ENNReal.measurable_ofReal.comp (measurable_compactWindowMass hCompact)
  · have he (p : LocallyFiniteBorelObservation X) : p.measure.restrict K univ=ENNReal.ofReal (p.measure.real K) := by
      rw [Measure.restrict_apply_univ,measureReal_def,ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    simp_rw [he]
    exact ENNReal.measurable_ofReal.comp (measurable_compactWindowMass hK)

theorem measurable_borelMass {B : Set X} (hB : MeasurableSet B) :
    Measurable (fun p : LocallyFiniteBorelObservation X ↦ p.measure B) := by
  let K := CompactExhaustion.choice X
  let mass (n : ℕ) (p : LocallyFiniteBorelObservation X) := (p.measure.restrict (K n)) B
  have hM (n : ℕ) : Measurable (mass n) :=
    (Measure.measurable_coe hB).comp (measurable_restrict_compact (K.isCompact n))
  have hMono : Monotone (fun n ↦ B ∩ K n) :=
    fun _ _ h ↦ inter_subset_inter_right _ (K.subset h)
  have hEq (p : LocallyFiniteBorelObservation X) : (⨆ n,mass n p)=p.measure B := by
    simp_rw [mass,Measure.restrict_apply hB]
    rw [← hMono.measure_iUnion,← inter_iUnion,K.iUnion_eq,inter_univ]
  rw [← funext hEq]
  exact Measurable.iSup hM

theorem measurable_measure : Measurable (measure (X:=X)) :=
  Measure.measurable_of_measurable_coe _ fun _ hB ↦ measurable_borelMass hB

theorem measurable_measure_restrict {B : Set X} (hB : MeasurableSet B) :
    Measurable (fun p : LocallyFiniteBorelObservation X ↦ p.measure.restrict B) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [Measure.restrict_apply hS]
  exact measurable_borelMass (hS.inter hB)

end NHBandPoisson.LocallyFiniteBorelObservation
