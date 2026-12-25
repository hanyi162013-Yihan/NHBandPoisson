module

public import NHBandPoisson.GaussianTailSquareMoment

/-! Gaussian tail bounds give uniform bounds on every even moment. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem exists_integral_evenPow_le_of_gaussianTail
    {c C x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 ≤ x₀) (p : ℕ) :
    ∃ K > (0:ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ},
      AEMeasurable X μ → (0 ≤ᵐ[μ] X) →
      (∀ x ≥ x₀, μ.real {v | x < X v} ≤ C*Real.exp (-c*x^2)) →
      Integrable (fun v ↦ (X v)^(p*2)) μ ∧
        (∫ v, (X v)^(p*2) ∂μ) ≤ K := by
  obtain ⟨K,hK,hExp⟩ := exists_integral_exp_sq_le_of_gaussianTail (C := C) hc hx₀
  let D := (p.factorial:ℝ)*(c/2)⁻¹^p
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) (pow_pos (inv_pos.mpr (by positivity)) p)
  refine ⟨D*K,mul_pos hD hK,?_⟩
  intro Ω _ μ _ X hX hX₀ hTail
  obtain ⟨hI,hB⟩ := hExp μ hX hX₀ hTail
  have hLe (x : ℝ) : x^(p*2) ≤ D*Real.exp ((c/2)*x^2) := by
    have h := Real.pow_div_factorial_le_exp (x := (c/2)*x^2) (by positivity) p
    have hEq : D*(((c/2)*x^2)^p/(p.factorial:ℝ)) = x^(p*2) := by
      dsimp [D]
      rw [mul_pow, ← pow_mul, Nat.mul_comm 2 p, inv_pow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p), hc.ne']
    exact hEq ▸ mul_le_mul_of_nonneg_left h hD.le
  have hDom := hI.const_mul D
  have hXI : Integrable (fun v ↦ (X v)^(p*2)) μ := by
    refine hDom.mono' (hX.pow_const (p*2)).aestronglyMeasurable ?_
    filter_upwards [hX₀] with v hv
    rw [Real.norm_of_nonneg (pow_nonneg hv _)]
    exact hLe _
  refine ⟨hXI,(integral_mono hXI hDom (fun v ↦ hLe (X v))).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hB hD.le

end NHBandPoisson
