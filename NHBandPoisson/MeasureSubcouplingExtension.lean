module

public import NHBandPoisson.MeasureFiberCoupling

/-! A joint submeasure with dominated marginals can be extended to a
coupling by adding a coupling of the residual marginals. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem exists_measureCoupling_extending_submeasure
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Measure (X×Y)) (h₁ : C.map Prod.fst≤μ) (h₂ : C.map Prod.snd≤ν) :
    ∃ P : Measure (X×Y),P.map Prod.fst=μ ∧ P.map Prod.snd=ν ∧ C≤P ∧
      ∀ E : Set (X×Y),MeasurableSet E → C E=0 → P E≤1-C univ := by
  let U := C.map Prod.fst
  let V := C.map Prod.snd
  let : IsFiniteMeasure U := isFiniteMeasure_of_le μ h₁
  let : IsFiniteMeasure V := isFiniteMeasure_of_le ν h₂
  have hm₁ : U univ=C univ := by simp [U,Measure.map_apply measurable_fst]
  have hm₂ : V univ=C univ := by simp [V,Measure.map_apply measurable_snd]
  have hRem : (μ-U) univ=(ν-V) univ := by
    rw [Measure.sub_apply MeasurableSet.univ h₁,Measure.sub_apply MeasurableSet.univ h₂,
      hm₁,hm₂,(measure_univ : μ univ=1),(measure_univ : ν univ=1)]
  obtain ⟨R,hR₁,hR₂⟩ := exists_measureCoupling_of_equal_mass hRem
  refine ⟨R+C,?_,?_,le_add_of_nonneg_left bot_le,?_⟩
  · rw [Measure.map_add _ _ measurable_fst,hR₁]
    exact Measure.sub_add_cancel_of_le h₁
  · rw [Measure.map_add _ _ measurable_snd,hR₂]
    exact Measure.sub_add_cancel_of_le h₂
  · intro E hE hC
    rw [Measure.add_apply,hC,add_zero]
    calc
      _ ≤ R univ := measure_mono (subset_univ _)
      _ = (R.map Prod.fst) univ := by simp [Measure.map_apply measurable_fst]
      _ = _ := by rw [hR₁,Measure.sub_apply MeasurableSet.univ h₁,hm₁,(measure_univ : μ univ=1)]

end NHBandPoisson
