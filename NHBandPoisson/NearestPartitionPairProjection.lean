module

public import NHBandPoisson.PoissonIIDTupleExclusionSum

/-! Null sets of two different coordinates remain null when the
other coordinates of the finite product are unrestricted. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped Classical

namespace NHBandPoisson

theorem quasiMeasurePreserving_pair_pi {I X : Type*} [Fintype I] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {i j : I} (h : i ≠ j) :
    QuasiMeasurePreserving (fun z : I → X ↦ (z i, z j)) (Measure.pi (fun _ : I ↦ ν)) (ν.prod ν) := by
  let e : Fin 2 ↪ I := ⟨![i,j], by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [h, Ne.symm h]⟩
  obtain ⟨E, hP, hE⟩ := exists_iidTupleSplit ν e
  have hp := ((measurePreserving_finTwoArrow ν).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_fst (μ := Measure.pi (fun _ : Fin 2 ↦ ν))
      (ν := Measure.pi (fun _ : {k : I // k ∉ range e} ↦ ν)))).comp hP.quasiMeasurePreserving
  apply hp.congr ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  apply Filter.Eventually.of_forall
  intro z
  change MeasurableEquiv.finTwoArrow (E z).1 = (z i, z j)
  rw [hE]
  rfl

end NHBandPoisson
