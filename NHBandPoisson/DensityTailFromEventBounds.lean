module

public import NHBandPoisson.WeakLimitFromUniformEventBounds
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Square-root event domination bounds the tail of the Radon–Nikodym
density by an inverse square. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measureReal_rnDeriv_toReal_tail_le_of_measureReal_le_sqrt
    {X : Type*} [MeasurableSpace X] {P Q : ProbabilityMeasure X} {C : ℝ}
    (h : ∀ A : Set X, MeasurableSet A →
      (P : Measure X).real A ≤ C * Real.sqrt ((Q : Measure X).real A))
    {t : ℝ} (ht : 0 < t) :
    (Q : Measure X).real {x | t ≤ ((P : Measure X).rnDeriv (Q : Measure X) x).toReal} ≤
      (C / t) ^ 2 := by
  let μ := (P : Measure X)
  let ν := (Q : Measure X)
  let f := μ.rnDeriv ν
  let A := {x | t ≤ (f x).toReal}
  have hAC : μ ≪ ν := absolutelyContinuous_of_measureReal_le_sqrt h
  have hf : Measurable f := μ.measurable_rnDeriv ν
  have hA : MeasurableSet A := measurableSet_le measurable_const (ENNReal.measurable_toReal.comp hf)
  have hLower : ENNReal.ofReal t * ν A ≤ μ A := by
    calc
      _ = ∫⁻ _ in A, ENNReal.ofReal t ∂ν := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in A, f x ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with x hx
        exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le
      _ = _ := by
        rw [← withDensity_apply f hA, Measure.withDensity_rnDeriv_eq _ _ hAC]
  have hReal : t * ν.real A ≤ μ.real A := by
    have h' := ENNReal.toReal_mono (measure_ne_top μ A) hLower
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] at h'
  let s := Real.sqrt (ν.real A)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = ν.real A := Real.sq_sqrt measureReal_nonneg
  change ν.real A ≤ (C / t) ^ 2
  rw [← hs₂]
  by_cases hZero : s = 0
  · rw [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  have hPos : 0 < s := lt_of_le_of_ne hs (Ne.symm hZero)
  have hComp : t * s ^ 2 ≤ C * s := by
    rw [hs₂]
    exact hReal.trans (h A hA)
  have hAux : s * t ≤ C := by
    have h' : (s * t) * s ≤ C * s := by
      convert hComp using 1
      ring
    exact le_of_mul_le_mul_right h' hPos
  exact pow_le_pow_left₀ hs ((le_div_iff₀ ht).mpr hAux) 2

end NHBandPoisson
