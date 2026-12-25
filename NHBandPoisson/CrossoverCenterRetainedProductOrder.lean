module

public import Mathlib.MeasureTheory.Measure.Prod

/-! Rearrange the exact retained product so that the Haar anchor and
strict Schur entries are the outer integration variables. -/

public section

open MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 5500000 in
theorem measurePreserving_crossoverCenterRetainedProductOrder
    {X S R A U : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace R]
    [MeasurableSpace A] [MeasurableSpace U]
    (νX : Measure X) (νS : Measure S) (νR : Measure R) (νA : Measure A) (νU : Measure U)
    [SFinite νX] [SFinite νS] [SFinite νR] [SFinite νA] [SFinite νU] :
    MeasurePreserving (fun z : (X×S)×(R×(A×U)) ↦ ((z.2.2.1,z.1.2),((z.2.2.2,z.2.1),z.1.1)))
      ((νX.prod νS).prod (νR.prod (νA.prod νU)))
      ((νA.prod νS).prod ((νU.prod νR).prod νX)) := by
  have h₁ := (MeasurePreserving.id (νX.prod νS)).prod
    ((measurePreserving_prodAssoc νR νA νU).symm MeasurableEquiv.prodAssoc)
  have h₂ := (measurePreserving_prodAssoc (νX.prod νS) (νR.prod νA) νU).symm
    MeasurableEquiv.prodAssoc
  have h₃₁ := measurePreserving_prodAssoc νX νS (νR.prod νA)
  have h₃₂ := (MeasurePreserving.id νX).prod (Measure.measurePreserving_swap (μ:=νS) (ν:=νR.prod νA))
  have h₃₃ := (MeasurePreserving.id νX).prod (measurePreserving_prodAssoc νR νA νS)
  have h₃₄ := (measurePreserving_prodAssoc νX νR (νA.prod νS)).symm MeasurableEquiv.prodAssoc
  have h₃₅ := Measure.measurePreserving_swap (μ:=νX.prod νR) (ν:=νA.prod νS)
  have h₃ := (h₃₅.comp (h₃₄.comp (h₃₃.comp (h₃₂.comp h₃₁)))).prod (MeasurePreserving.id νU)
  have h₄ := measurePreserving_prodAssoc (νA.prod νS) (νX.prod νR) νU
  have h₅₁ := Measure.measurePreserving_swap (μ:=νX.prod νR) (ν:=νU)
  have h₅₂ := (MeasurePreserving.id νU).prod (Measure.measurePreserving_swap (μ:=νX) (ν:=νR))
  have h₅₃ := (measurePreserving_prodAssoc νU νR νX).symm MeasurableEquiv.prodAssoc
  have h₅ := (MeasurePreserving.id (νA.prod νS)).prod (h₅₃.comp (h₅₂.comp h₅₁))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

end NHBandPoisson
