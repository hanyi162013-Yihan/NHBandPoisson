module

public import Mathlib.MeasureTheory.Measure.Count

/-! A measurable map that is injective on the counted set carries
its counting measure to counting measure on the image. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem map_count_restrict_of_injective {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {f : X → Y} (hf : Measurable f) (hInj : Injective f) (K : Set X) :
    (Measure.count.restrict K).map f = Measure.count.restrict (f '' K) := by
  ext B hB
  rw [Measure.map_apply hf hB,Measure.restrict_apply (hf hB),Measure.restrict_apply hB,
    ← image_preimage_inter,Measure.count_injective_image hInj]

theorem map_count_restrict_of_injOn {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {f : X → Y} (hf : Measurable f) {K : Set X} (hK : K.Countable) (hInj : InjOn f K) :
    (Measure.count.restrict K).map f = Measure.count.restrict (f '' K) := by
  ext B hB
  let V := f ⁻¹' B ∩ K
  have hV : V.Countable := hK.mono inter_subset_right
  have hF : InjOn f V := hInj.mono inter_subset_right
  rw [Measure.map_apply hf hB,Measure.restrict_apply (hf hB),Measure.restrict_apply hB,← image_preimage_inter,
    Measure.count_apply hV.measurableSet,Measure.count_apply (hV.image f).measurableSet,hF.encard_image]

end NHBandPoisson
