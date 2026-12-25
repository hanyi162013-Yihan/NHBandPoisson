module

public import NHBandPoisson.RealWassersteinOne

/-! A zero optimal real transport cost forces the coupling
to lie on the diagonal and hence its marginals to coincide. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem realWassersteinOne_eq_zero_iff (P Q : ProbabilityMeasure ℝ) :
    realWassersteinOne P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    let π := (realQuantileCoupling (P : Measure ℝ) (Q : Measure ℝ) : Measure (ℝ × ℝ))
    have hZ : (∫⁻ p, ENNReal.ofReal |p.1-p.2| ∂π) = 0 := by
      rw [cost_realQuantileCoupling_eq_lintegral_abs_tail_sub,← realWassersteinOne_eq_lintegral_abs_tail_sub P Q,h]
    have hD : Measurable (fun p : ℝ × ℝ ↦ p.1-p.2) := measurable_fst.sub measurable_snd
    have hM : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.1-p.2|) :=
      (continuous_abs.measurable.comp hD).ennreal_ofReal
    have hEq : (Prod.fst : ℝ × ℝ → ℝ) =ᵐ[π] Prod.snd := by
      filter_upwards [(lintegral_eq_zero_iff hM).mp hZ] with p hp
      have he : ENNReal.ofReal |p.1-p.2| = 0 := hp
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp he) (abs_nonneg _)))
    obtain ⟨h₁,h₂⟩ := realQuantileCoupling_marginals (P : Measure ℝ) (Q : Measure ℝ)
    exact ProbabilityMeasure.toMeasure_injective (h₁.symm.trans ((Measure.map_congr hEq).trans h₂))
  · rintro rfl
    rw [realWassersteinOne_eq_lintegral_abs_tail_sub]
    simp

end NHBandPoisson
