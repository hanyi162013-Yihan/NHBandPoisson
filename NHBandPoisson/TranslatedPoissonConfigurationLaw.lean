module

public import NHBandPoisson.WindowFamilyImagePointProcessLimit
public import NHBandPoisson.TranslatedBorelWindowCountLimit

/-! A Poisson restriction to an area-disjoint translated window has
the fixed original intensity after undoing the translation. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem map_volume_restrict_translatedWindow_sub (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    ((volume : Measure ℂ).restrict (translatedWindow a B)).map (fun z ↦ z-a) = volume.restrict B := by
  have hSub : Measurable (fun z : ℂ ↦ z-a) := measurable_id.sub_const a
  rw [translatedWindow_eq_preimage, ← Measure.restrict_map hSub hB]
  have he : (volume : Measure ℂ).map (fun z ↦ z-a) = volume := by
    simpa only [sub_eq_add_neg] using (map_add_right_eq_self (volume : Measure ℂ) (-a))
  rw [he]

theorem unitWindowFamilyImageLaw_recenter_translatedWindows {I : Type*} [Fintype I]
    (a : I → ℂ) {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBb : ∀ i,Bornology.IsBounded (B i))
    (hUb : ∀ i,Bornology.IsBounded (translatedWindow (a i) (B i)))
    (hDis : ∀ i j,i ≠ j → volume (translatedWindow (a i) (B i)∩translatedWindow (a j) (B j))=0) :
    (unitWindowFamilyImageLaw
      (fun i ↦ measurableSet_translatedWindow (a i) (hB i)) hUb
      (T:=fun i z ↦ z-a i) (fun i ↦ measurable_id.sub_const (a i)) : Measure (I → PlanarVagueMeasure)) =
      Measure.pi (fun i ↦ (FinitePlanarPoisson.windowLaw (B i) (hBb i):Measure PlanarVagueMeasure)) := by
  rw [unitWindowFamilyImageLaw_toMeasure_eq_pi_of_areaDisjoint _ _ _ hDis]
  congr 1
  funext i
  have h := map_volume_restrict_translatedWindow_sub (a i) (hB i)
  unfold FinitePlanarPoisson.windowLaw
  congr 2

end NHBandPoisson
