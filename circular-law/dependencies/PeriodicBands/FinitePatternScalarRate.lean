module

public import PeriodicBands.OriginalPatternScalarSmallBall
public import PeriodicBands.OriginalRealSmallBallRate

/-! # Uniform real scalar concentration over every prescribed finite law pattern -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def RealPatternConcentration {F : Type*} (laws : F → RealEntryLaw) (c C : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ tags : Fin k → F, ∀ a : Fin k → ℝ, ∀ β u : ℝ,
    0 < β → (∀ i, β ≤ |a i|) →
    (Measure.pi (fun i : Fin k => (laws (tags i)).law)).real {x | |realLinearForm a x - u| < c * β} ≤ C / Real.sqrt k

theorem finite_family_real_pattern_concentration {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ RealPatternConcentration laws c C := by
  obtain ⟨p, δ, hp, hδ, boxes, ρ, hData⟩ := finite_family_common_selectors laws
  let νpos (f : F) := (laws f).law[|Icc (boxes f).ap (boxes f).bp]
  let νneg (f : F) := (laws f).law[|Icc (boxes f).an (boxes f).bn]
  letI : ∀ f, IsProbabilityMeasure (νpos f) := fun f => (boxes f).positive_probability
  letI : ∀ f, IsProbabilityMeasure (νneg f) := fun f => (boxes f).negative_probability
  letI : ∀ f, IsProbabilityMeasure (ρ f) := fun f => (hData f).1
  let C := 4 * (1 - (p : ℝ)) / (p : ℝ) + 2 / Real.sqrt (p : ℝ)
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ / 2, C, by positivity, hC, ?_⟩
  intro k hk tags a β u hβ ha
  letI : NeZero k := ⟨hk.ne'⟩
  have hGap (i : Fin k) : ∀ᵐ x ∂selectorAuxMeasure p (νpos (tags i)) (νneg (tags i)) (ρ (tags i)),
      δ ≤ x.2.1.1 - x.2.1.2 := by
    have h := selectorAux_separation_ae (laws (tags i)).law (ρ (tags i)) p
      (boxes (tags i)).ap (boxes (tags i)).bp (boxes (tags i)).an (boxes (tags i)).bn
    exact h.mono (fun x hx => (hData (tags i)).2.2.trans hx)
  have hSep := selectorPattern_separation_ae p (fun i : Fin k => νpos (tags i))
    (fun i => νneg (tags i)) (fun i => ρ (tags i)) hGap
  have hBound := scalar_concentration_from_selector_pattern (fun i : Fin k => laws (tags i)) p
    (fun i => νpos (tags i)) (fun i => νneg (tags i)) (fun i => ρ (tags i))
    (fun i => (hData (tags i)).2.1) hp hδ hSep a (u := u) hβ ha
  have h := hBound.trans (by simpa [C] using selector_error_le_sqrt_rate p hp hk)
  have hRadius : (δ / 2) * β = β * δ / 2 := by ring
  rw [hRadius]
  exact h

end PeriodicBands
