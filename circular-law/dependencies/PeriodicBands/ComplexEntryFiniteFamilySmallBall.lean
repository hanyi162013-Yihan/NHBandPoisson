module

public import PeriodicBands.ComplexEntrySubsetConcentration
public import Mathlib.Combinatorics.Pigeonhole

/-! # Complex-entry small balls for every independent pattern from a finite family -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem finite_family_centered_complex_entry_small_ball {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → CenteredUnitLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, ∀ tags : Fin n → F, ∀ a : Fin n → ℂ,
        ∀ s : Finset (Fin n), s.Nonempty → ∀ β : ℝ, ∀ u : ℂ,
        0 < β → (∀ i ∈ s, β ≤ ‖a i‖) →
        (Measure.pi (fun i : Fin n => (laws (tags i)).law)).real
          {x | ‖complexEntryLinearForm a x - u‖ < c * β} ≤ C / Real.sqrt s.card := by
  classical
  choose c C hc hC hSmall using fun f => centered_complex_entry_scalar_small_ball (laws f)
  let c₀ := Finset.univ.inf' Finset.univ_nonempty c
  let C₀ := ∑ f, C f
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr (fun f _ => hc f)
  have hcLe (f : F) : c₀ ≤ c f := Finset.inf'_le c (Finset.mem_univ f)
  have hC₀ : 0 < C₀ := by
    apply Finset.sum_pos'
    · exact fun f _ => (hC f).le
    · exact ⟨Classical.choice inferInstance, Finset.mem_univ _, hC _⟩
  have hCLe (f : F) : C f ≤ C₀ := Finset.single_le_sum (fun f _ => (hC f).le) (Finset.mem_univ f)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine ⟨c₀, Fintype.card F * C₀, hc₀, mul_pos hF hC₀, ?_⟩
  intro n tags a s hs β u hβ ha
  have hPigeon : (Finset.univ : Finset F).card • ((s.card : ℝ) / Fintype.card F) ≤ (s.card : ℝ) := by
    simp only [Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (mul_div_cancel₀ (s.card : ℝ) hF.ne')
  obtain ⟨f, _, hf⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := s) (t := (Finset.univ : Finset F)) (f := tags)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hPigeon
  let t := s.filter (fun i => tags i = f)
  have hCount : (s.card : ℝ) ≤ (Fintype.card F : ℝ) * t.card := by
    have h := (div_le_iff₀ hF).mp hf
    simpa only [mul_comm] using h
  have ht : t.Nonempty := by
    by_contra he
    have ht0 : t.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    rw [ht0, Nat.cast_zero, mul_zero] at hCount
    have hsPos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
    linarith
  letI : Nonempty t := ht.coe_sort
  have hLaw : (fun i : t => (laws (tags i)).law) = (fun _ : t => (laws f).law) := by
    funext i
    rw [(Finset.mem_filter.mp i.property).2]
  have hConditional (v : ℂ) : (Measure.pi (fun i : t => (laws (tags i)).law)).real
      {y | ‖complexEntryLinearForm (fun i : t => a i) y - v‖ < c₀ * β} ≤ C f / Real.sqrt t.card := by
    rw [hLaw]
    have hSub : {y : t → ℂ | ‖complexEntryLinearForm (fun i : t => a i) y - v‖ < c₀ * β} ⊆
        {y : t → ℂ | ‖complexEntryLinearForm (fun i : t => a i) y - v‖ < c f * β} := by
      intro y hy
      exact hy.trans_le (mul_le_mul_of_nonneg_right (hcLe f) hβ.le)
    exact (measureReal_mono (μ := Measure.pi (fun _ : t => (laws f).law))
      (h₂ := measure_ne_top _ _) hSub).trans (by
        simpa only [Fintype.card_coe] using complex_scalar_bound_finite_index (laws f) (hSmall f)
          (fun i : t => a i) (u := v) hβ (fun i => ha i (Finset.mem_filter.mp i.property).1))
  have hFull := complex_linear_form_subset_probability_bound (fun i : Fin n => (laws (tags i)).law)
    a t (c₀ * β) (C f / Real.sqrt t.card) hConditional u
  have htPos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hsPos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hCount₂ : (s.card : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * t.card := by
    have hFF : (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by nlinarith
    exact hCount.trans (mul_le_mul_of_nonneg_right hFF (Nat.cast_nonneg _))
  have hRoot := Real.sqrt_le_sqrt hCount₂
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hF.le] at hRoot
  have hRate : C₀ / Real.sqrt t.card ≤ (Fintype.card F * C₀) / Real.sqrt s.card := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr htPos) (Real.sqrt_pos.mpr hsPos)).mpr
    calc
      C₀ * Real.sqrt s.card ≤ C₀ * ((Fintype.card F : ℝ) * Real.sqrt t.card) :=
        mul_le_mul_of_nonneg_left hRoot hC₀.le
      _ = (Fintype.card F * C₀) * Real.sqrt t.card := by ring
  exact hFull.trans ((div_le_div_of_nonneg_right (hCLe f) (Real.sqrt_nonneg _)).trans hRate)

theorem finite_family_centered_complex_entry_weighted_small_ball
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell : ℝ} (hell : 0 < ell) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, ∀ tags : Fin n → F, ∀ a : Fin n → ℂ, ∀ θ : Fin n → ℝ,
        ∀ s : Finset (Fin n), s.Nonempty → ∀ β : ℝ, ∀ u : ℂ,
        0 < β → (∀ i ∈ s, β ≤ ‖a i‖) → (∀ i ∈ s, ell ≤ θ i) →
        (Measure.pi (fun i : Fin n => (laws (tags i)).law)).real
          {x | ‖complexEntryLinearForm (fun i => a i * (θ i : ℂ)) x - u‖ < c * β} ≤
          C / Real.sqrt s.card := by
  obtain ⟨c, C, hc, hC, hSmall⟩ := finite_family_centered_complex_entry_small_ball laws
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
