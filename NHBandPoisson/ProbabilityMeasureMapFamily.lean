module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! A jointly continuous readout depends continuously on its deterministic
parameter and the weak law of its random input. -/

@[expose] public section

open Function MeasureTheory TopologicalSpace

namespace NHBandPoisson

theorem continuous_probabilityMeasure_map_family {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology A] [SecondCountableTopology X]
    [PseudoMetrizableSpace A] [PseudoMetrizableSpace X]
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace A] [BorelSpace X] [BorelSpace Y]
    {F : A × X → Y} (hF : Continuous F) :
    Continuous (fun p : A × ProbabilityMeasure X ↦ p.2.map (fun x ↦ F (p.1,x))) := by
  let G (p : A × ProbabilityMeasure X) := (diracProba p.1).prod p.2
  have hG : Continuous G := ProbabilityMeasure.continuous_prod.comp
    ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd)
  refine ((ProbabilityMeasure.continuous_map hF).comp hG).congr fun p ↦ ?_
  have hJ : Measurable (Prod.mk p.1 : X → A × X) := measurable_const.prodMk measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.dirac p.1).prod (p.2 : Measure X)).map F =
    (p.2 : Measure X).map (fun x ↦ F (p.1,x))
  rw [Measure.dirac_prod,Measure.map_map hF.measurable hJ]
  rfl

end NHBandPoisson

