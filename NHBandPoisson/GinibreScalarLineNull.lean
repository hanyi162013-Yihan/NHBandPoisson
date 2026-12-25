module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! A measurable set is null if every parallel scalar line meets it countably. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem volume_eq_zero_of_countable_scalar_lines {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (s : Set E) (hs : MeasurableSet s) (v : E)
    (hLine : ∀ x : E, {t : ℝ | x+t • v ∈ s}.Countable) :
    μ s=0 := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let T : Set (E × ℝ) := {p | p.1+p.2 • v ∈ s}
  have hT : MeasurableSet T :=
    hs.preimage ((continuous_fst.add (continuous_snd.smul continuous_const)).measurable)
  have hν : ν univ=1 := by simp [ν,Real.volume_Icc]
  have hProd : (μ.prod ν) T=0 := by
    rw [Measure.prod_apply hT]
    have h (x : E) : ν (Prod.mk x ⁻¹' T)=0 := by
      change ν {t : ℝ | x+t • v ∈ s}=0
      exact (hLine x).measure_zero ν
    simp only [h,lintegral_zero]
  have hProd' : (μ.prod ν) T=μ s := by
    rw [Measure.prod_apply_symm hT]
    have h (t : ℝ) : μ ((fun x ↦ (x,t)) ⁻¹' T)=μ s := by
      change μ ((fun x ↦ x+t • v) ⁻¹' s)=μ s
      rw [measure_preimage_add_right]
    simp only [h,lintegral_const,hν,mul_one]
  exact hProd'.symm.trans hProd

end NHBandPoisson
