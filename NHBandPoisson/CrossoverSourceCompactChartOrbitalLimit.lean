module

public import NHBandPoisson.CrossoverSourceCompactChartOrbital

/-! On the closed part of the actual compact chart, the physical
three-point quadratic insertion converges to the orbital integral
evaluated on the decoded path. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 4100000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactChart_orbitalError_gt_anchored
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    [∀ j, IsFiniteMeasure (ν j)]
    {k : ℕ} (u₀ : ComplexUnitary (Fin k)) (D : M[k]) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (A : ∀ j, Set (Ω j))
    (ξ : ∀ j, Ω j → Fin (l j + 1) → M[k])
    (hHerm : ∀ j x i, (ξ j x i).IsHermitian)
    (hTube : ∀ δ > 0, Tendsto (fun j ↦ (ν j).real
      {x | ∃ i, δ < ‖fun a b : Fin k ↦ ξ j x i a b‖}) atTop (𝓝 0))
    (u : ∀ j, Ω j → C(unitInterval, M[k]))
    (hTight : ∀ d > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      ∀ᶠ j in atTop, (ν j).real {x | u j x ∉ K} ≤ d) :
    let γ j (x : Ω j) (i : Fin (l j + 1)) := ginibreHermitianExponential (ξ j x i) (hHerm j x i)
    let U j (x : Ω j) (i : Fin (l j + 1)) := u₀ * ginibreGroupIntervalProduct (γ j x) 0 i.val
    (∀ j, ∀ᵐ x ∂ν j, x ∈ A j → ginibreOrderedFinProduct (γ j x) = 1) →
    (∀ j x i, u j x (crossoverGridEndpoint (l j) i.castSucc) = (U j x i).val) →
    let Y j (x : Ω j) :=
      (∑ i, (ginibreConjugatedSource D (U j x i) * (ginibreRingRadialAngularFactor (U j x) i)⁻¹ * Dᴴ).trace) /
        (l j + 1 : ℂ)
    let Z j (x : Ω j) := crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D (u j x))
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖Y j x - Z j x‖}) atTop (𝓝 0) := by
  intro γ U hClosed hGrid Y Z ε hε
  obtain ⟨δ, hδ, hBound⟩ := exists_norm_crossoverSourceCompact_angularInverse_orbital_sub_le_anchored D (half_pos hε)
  let W j (x : Ω j) := crossoverSourceGridAverage (l j) (crossoverSourceCompactOrbitalReadout D (u j x))
  let P j : Set (Ω j) := {x | ∃ i, δ < ‖fun a b : Fin k ↦ ξ j x i a b‖}
  let R j : Set (Ω j) := {x | ε / 2 < ‖W j x - Z j x‖}
  have hP : Tendsto (fun j ↦ (ν j).real (P j)) atTop (𝓝 0) := hTube δ hδ
  have hR : Tendsto (fun j ↦ (ν j).real (R j)) atTop (𝓝 0) :=
    tendsto_measureReal_norm_crossoverSourceCompact_orbitalReadout_gt ν D l hl u hTight (ε / 2) (half_pos hε)
  have hOuter : Tendsto (fun j ↦ (ν j).real (P j) + (ν j).real (R j)) atTop (𝓝 0) := by
    simpa only [add_zero] using hP.add hR
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hOuter
  filter_upwards [hl.eventually_ge_atTop 2] with j hj
  have hSub : {x | x ∈ A j ∧ ε < ‖Y j x - Z j x‖} ≤ᵐ[ν j] P j ∪ R j := by
    filter_upwards [hClosed j] with x hx hx'
    by_contra h
    have hp : x ∉ P j := fun hp ↦ h (Or.inl hp)
    have hr : ‖W j x - Z j x‖ ≤ ε / 2 := le_of_not_gt fun h' ↦ h (Or.inr h')
    have hSmall (i : Fin (l j + 1)) : ‖fun a b : Fin k ↦ ξ j x i a b‖ ≤ δ :=
      le_of_not_gt fun h' ↦ hp ⟨i,h'⟩
    have hW : W j x = (∑ i, (ginibreConjugatedSource D (U j x i) * Dᴴ).trace) / (l j + 1 : ℂ) := by
      unfold W crossoverSourceGridAverage
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [crossoverSourceCompactOrbitalReadout, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        hGrid, ginibreConjugatedSource]
    have hY : ‖Y j x - W j x‖ ≤ ε / 2 := by
      rw [hW]
      exact (hBound u₀ (l j) (by omega) (ξ j x) (hHerm j x) hSmall (hx hx'.1)).2
    have hAll : ‖Y j x - Z j x‖ ≤ ε := by
      rw [show Y j x - Z j x = (Y j x - W j x) + (W j x - Z j x) by abel]
      exact (norm_add_le _ _).trans ((add_le_add hY hr).trans_eq (add_halves _))
    exact (not_lt_of_ge hAll) hx'.2
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)).trans (measureReal_union_le _ _)

set_option maxHeartbeats 4100000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactChart_orbitalError_gt
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    [∀ j, IsFiniteMeasure (ν j)]
    {k : ℕ} (D : M[k]) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (A : ∀ j, Set (Ω j))
    (ξ : ∀ j, Ω j → Fin (l j + 1) → M[k])
    (hHerm : ∀ j x i, (ξ j x i).IsHermitian)
    (hTube : ∀ δ > 0, Tendsto (fun j ↦ (ν j).real
      {x | ∃ i, δ < ‖fun a b : Fin k ↦ ξ j x i a b‖}) atTop (𝓝 0))
    (u : ∀ j, Ω j → C(unitInterval, M[k]))
    (hTight : ∀ d > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      ∀ᶠ j in atTop, (ν j).real {x | u j x ∉ K} ≤ d) :
    let γ j (x : Ω j) (i : Fin (l j + 1)) := ginibreHermitianExponential (ξ j x i) (hHerm j x i)
    let U j (x : Ω j) (i : Fin (l j + 1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
    (∀ j, ∀ᵐ x ∂ν j, x ∈ A j → ginibreOrderedFinProduct (γ j x) = 1) →
    (∀ j x i, u j x (crossoverGridEndpoint (l j) i.castSucc) = (U j x i).val) →
    let Y j (x : Ω j) :=
      (∑ i, (ginibreConjugatedSource D (U j x i) * (ginibreRingRadialAngularFactor (U j x) i)⁻¹ * Dᴴ).trace) /
        (l j + 1 : ℂ)
    let Z j (x : Ω j) := crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D (u j x))
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖Y j x - Z j x‖}) atTop (𝓝 0) := by
  have h := tendsto_measureReal_norm_crossoverSourceCompactChart_orbitalError_gt_anchored
    ν 1 D l hl A ξ hHerm hTube u hTight
  simpa only [one_mul] using h

end NHBandPoisson
