module

public import PeriodicBands.OriginalPatternSubset
public import PeriodicBands.ComplexCoefficientProjection

/-! # Equation (C.16) for finite families of original centered unit-variance laws

Constants are uniform in the number of coordinates, prescribed law pattern,
complex coefficients, complex shift, and positive weights bounded below.
Only the number of coefficients of magnitude at least beta enters the rate.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem RealPatternConcentration.complex_subset {F : Type*} {laws : F → RealEntryLaw} {c C : ℝ}
    (hSmall : RealPatternConcentration laws c C) (hC : 0 ≤ C)
    {ι : Type*} [Fintype ι] (tags : ι → F) (a : ι → ℂ) (s : Finset ι) (hs : s.Nonempty)
    {β : ℝ} {u : ℂ} (hβ : 0 < β) (ha : ∀ i ∈ s, β ≤ ‖a i‖) :
    (Measure.pi (fun i : ι => (laws (tags i)).law)).real {x | ‖complexLinearForm a x - u‖ < (c / 2) * β} ≤
      (2 * C) / Real.sqrt s.card := by
  obtain ⟨b, t, hts, hCard, hProj⟩ := complex_coefficients_common_projection a s ha
  have ht : t.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hs; omega)
  have hReal := hSmall.subset tags (fun i => complexProjection b (a i)) t ht
    (u := complexProjection b u) (by positivity : 0 < β / 2) hProj
  have hSub : {x | ‖complexLinearForm a x - u‖ < (c / 2) * β} ⊆
      {x | |realLinearForm (fun i => complexProjection b (a i)) x - complexProjection b u| < c * (β / 2)} := by
    intro x hx
    change ‖complexLinearForm a x - u‖ < (c / 2) * β at hx
    change |realLinearForm (fun i => complexProjection b (a i)) x - complexProjection b u| < c * (β / 2)
    have hProjection := complexProjection_abs_le_norm b (complexLinearForm a x - u)
    rw [complexProjection_linearForm] at hProjection
    linarith
  exact (measureReal_mono (μ := Measure.pi (fun i : ι => (laws (tags i)).law))
    (h₂ := measure_ne_top _ _) hSub).trans
      (hReal.trans (sqrt_count_concentration_comparison (Finset.card_pos.mpr hs) hCard hC))

theorem finite_family_complex_scalar_smallBall {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, ∀ tags : Fin n → F, ∀ a : Fin n → ℂ, ∀ s : Finset (Fin n), s.Nonempty →
      ∀ β : ℝ, ∀ u : ℂ, 0 < β → (∀ i ∈ s, β ≤ ‖a i‖) →
      (Measure.pi (fun i : Fin n => (laws (tags i)).law)).real {x | ‖complexLinearForm a x - u‖ < c * β} ≤
        C / Real.sqrt s.card := by
  obtain ⟨c, C, hc, hC, hSmall⟩ := finite_family_real_pattern_concentration laws
  exact ⟨c / 2, 2 * C, by positivity, by positivity,
    fun _ tags a s hs _ _ hβ ha => hSmall.complex_subset hC.le tags a s hs hβ ha⟩

theorem finite_family_weighted_complex_smallBall {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, ∀ tags : Fin n → F, ∀ a : Fin n → ℂ, ∀ θ : Fin n → ℝ,
      ∀ s : Finset (Fin n), s.Nonempty → ∀ β : ℝ, ∀ u : ℂ,
      0 < β → (∀ i ∈ s, β ≤ ‖a i‖) → (∀ i ∈ s, ell ≤ θ i) →
      (Measure.pi (fun i : Fin n => (laws (tags i)).law)).real
        {x | ‖complexLinearForm (fun i => a i * (θ i : ℂ)) x - u‖ < c * β} ≤ C / Real.sqrt s.card := by
  obtain ⟨c, C, hc, hC, hSmall⟩ := finite_family_complex_scalar_smallBall laws
  refine ⟨c * ell, C, mul_pos hc hell, hC, ?_⟩
  intro n tags a θ s hs β u hβ ha hθ
  have hCoeff (i : Fin n) (hi : i ∈ s) : β * ell ≤ ‖a i * (θ i : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hell.le.trans (hθ i hi))]
    exact mul_le_mul (ha i hi) (hθ i hi) hell.le (norm_nonneg _)
  have h := hSmall n tags (fun i => a i * (θ i : ℂ)) s hs (β * ell) u (mul_pos hβ hell) hCoeff
  have hRadius : (c * ell) * β = c * (β * ell) := by ring
  rw [hRadius]
  exact h

end PeriodicBands
