module

public import CrossoverBulkMovingWindow
public import NHBandPoisson.ExpandedGinibreDensity

/-! The density assertion of Theorem 1.8(a) of BandColumn_expanded.
The microscopic scale is √(WL), and the divided density here is the
quotient by the squared Vandermonde alone. Its value at coincidences
is specified by the continuous Schur formula. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem expanded_critical_aspect (W L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) (hL : Tendsto L atTop atTop)
    {τ : ℝ} (hA : Tendsto (fun n ↦ (L n:ℝ) / (W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ((L n - 1:ℕ) + 1:ℝ) / ((1 + (W n - 1):ℕ):ℝ)) atTop (𝓝 τ) := by
  apply hA.congr'
  filter_upwards [hW.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with n hw hl
  rw [← Nat.cast_add_one,Nat.sub_add_cancel hl,Nat.add_sub_of_le hw]

/-- Factorization throughout the tuple space identifies the divided
density with the actual quotient away from coincidences. -/
theorem expanded_critical_division {k : ℕ} {f g : (Fin k → ℂ) → ℝ}
    (h : ∀ x, f x = squaredVandermonde x * g x) {x : Fin k → ℂ} (hx : Function.Injective x) :
    f x / squaredVandermonde x = g x := by
  have hV : squaredVandermonde x ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  rw [h,mul_comm,mul_div_cancel_right₀ _ hV]

/-- The two locally uniform limits at order j+1, including the
identification with the rescaled physical factorial intensity. -/
def ExpandedCriticalDensity (W L : ℕ → ℕ) (a : ℕ → ℂ) (j : ℕ) {σ : ℝ} (hσ : 0 < σ) : Prop :=
  let F := crossoverCenterCanonicalFactorialDensity j hσ
  let G := fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re / ginibreOrbitalCorrelationConstant (j+1)
  TendstoLocallyUniformly (fun n ↦ ringGinibreSchurDensity (W n) (L n) (j+1) (a n)) F atTop ∧
  TendstoLocallyUniformly (fun n ↦ ringGinibreSchurDividedDensity (W n) (L n) (j+1) (a n)) G atTop ∧
  Continuous F ∧ Continuous G ∧ (∀ x, F x = squaredVandermonde x * G x) ∧
  ∀ᶠ n in atTop,
    let f := ringGinibreSchurDensity (W n) (L n) (j+1) (a n)
    let g := ringGinibreSchurDividedDensity (W n) (L n) (j+1) (a n)
    Continuous f ∧ Continuous g ∧ (∀ x, f x = squaredVandermonde x * g x) ∧
    ∃ ρ : (Fin (j+1) → ℂ) → ℝ, Continuous ρ ∧ (∀ z, 0 ≤ ρ z) ∧
      bandSpectralFactorialIntensity (matrixLaw (W n) (L n)) (j+1) 1 0 =
        volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) ∧
      ∀ b : ℂ, expandedGinibreRescaledDensity (W n) (L n) ρ b =
        ringGinibreSchurDensity (W n) (L n) (j+1) b

private theorem expanded_critical_divided_limit (W L : ℕ → ℕ) (a : ℕ → ℂ)
    (hW : Tendsto W atTop atTop) (hL : Tendsto L atTop atTop)
    (j : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (h : TendstoLocallyUniformly
      (fun n ↦ crossoverBulkFiniteDividedDensity (L n-1) (W n-1) (j+1) (a n))
      (fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re) atTop) :
    TendstoLocallyUniformly (fun n ↦ ringGinibreSchurDividedDensity (W n) (L n) (j+1) (a n))
      (fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re / ginibreOrbitalCorrelationConstant (j+1))
      atTop := by
  let c := ginibreOrbitalCorrelationConstant (j+1)
  have hc : c ≠ 0 := (ginibreOrbitalCorrelationConstant_pos _).ne'
  have hC : TendstoLocallyUniformly (fun _ : ℕ ↦ fun _ : Fin (j+1) → ℂ ↦ c⁻¹)
      (fun _ ↦ c⁻¹) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε x
    exact ⟨univ,univ_mem,.of_forall fun _ _ _ ↦ by simp [hε]⟩
  have hD := h.mul₀ hC (continuous_crossoverCenterCanonicalLimit_re j hσ) continuous_const
  simp only [div_eq_mul_inv]
  refine hD.congr_inseparable ?_
  filter_upwards [hW.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with n hw hl x
  apply Inseparable.of_eq
  change (c * ringGinibreSchurDividedDensity (1+(W n-1)) (L n-1+1) (j+1) (a n) x) * c⁻¹ = _
  rw [Nat.add_sub_of_le hw,Nat.sub_add_cancel hl,mul_comm c,mul_assoc,mul_inv_cancel₀ hc,mul_one]

/-- **Theorem 1.8(a), densities.** The physical dimensions W and L may
vary along any sequence with the stated aspect limit. -/
theorem expanded_critical_densities {τ : ℝ} (hτ : 0 < τ) (W L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) (hL : Tendsto L atTop atTop)
    (hA : Tendsto (fun n ↦ (L n:ℝ) / (W n:ℝ)) atTop (𝓝 τ))
    (a : ℕ → ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖ < 1) (ha : Tendsto a atTop (𝓝 a₀))
    (hσ : 0 < τ / (1-‖a₀‖^2)) : ∀ j : ℕ, ExpandedCriticalDensity W L a j hσ := by
  obtain ⟨hF,hG,_⟩ := critical_crossover_throughout_bulk hτ
    (fun n ↦ L n-1) (fun n ↦ W n-1) ((tendsto_sub_atTop_nat 1).comp hL)
    ((tendsto_sub_atTop_nat 1).comp hW) (expanded_critical_aspect W L hW hL hA) a a₀ ha₀ ha
  intro j
  refine ⟨?_,expanded_critical_divided_limit W L a hW hL j hσ (hG j),
    continuous_crossoverCenterCanonicalFactorialDensity j hσ,
    (continuous_crossoverCenterCanonicalLimit_re j hσ).div_const _,?_,?_⟩
  · refine (hF j).congr_inseparable ?_
    filter_upwards [hW.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with n hw hl x
    apply Inseparable.of_eq
    rw [crossoverBulkFiniteFactorialDensity,Nat.add_sub_of_le hw,Nat.sub_add_cancel hl]
  · intro x
    unfold crossoverCenterCanonicalFactorialDensity crossoverCenterFactorialDensity
      squaredVandermonde ginibreOrbitalCorrelationConstant
    rw [mul_div_assoc]
  · obtain ⟨W₀,hC⟩ := exists_continuous_ringGinibreSchurDividedDensity (j+1)
    filter_upwards [hW.eventually_ge_atTop W₀,hW.eventually_ge_atTop
      (schurFlagRegularityMinWidth (j+1)),hL.eventually_ge_atTop 3] with n hw hmin hl
    have hg := hC hw hl (a n)
    exact ⟨(continuous_squaredVandermonde _).mul hg,hg,fun _ ↦ rfl,
      expanded_ginibre_physical_density hl hmin⟩

end NHBandPoisson
