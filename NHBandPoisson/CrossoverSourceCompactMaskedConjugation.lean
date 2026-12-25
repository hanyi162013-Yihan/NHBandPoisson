module

public import NHBandPoisson.CrossoverSourceCompactMaskedMatrix
public import NHBandPoisson.CrossoverSourcePathFreezing

/-! Arbitrary deterministic subset estimates feed path freezing under
the compact spectral heat bridge, with dependent conjugating paths. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_crossoverSource_l2Norm_le_entrywise (k : ℕ) :
    ∃ B > 0, ∀ A : M[k], ‖A‖ ≤ B * ‖fun a b : Fin k ↦ A a b‖ := by
  let V := Fin k → Fin k → ℂ
  let L : V →L[ℂ] M[k] := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨‖L‖ + 1, by positivity, fun A ↦ ?_⟩
  have h := L.le_opNorm (fun a b : Fin k ↦ A a b)
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

set_option maxHeartbeats 2200000 in
theorem tendsto_measureReal_crossoverSourceCompact_conjugated_blocks_gt
    (k N : ℕ) (l : ℕ → ℕ) (t a : ℕ → ℝ) (ht : ∀ j, 0 < t j) {T : ℝ} (hT : 0 < T)
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun j ↦ (l j + 1 : ℝ) * (a j)^2) atTop (𝓝 0))
    (F : ℕ → (Fin (N + 1) → G[k]) → M[k]) (hF : ∀ j, Measurable (F j))
    (u : ∀ j, (Fin (l j + 1) → G[k]) → C(unitInterval, M[k]))
    (s : ∀ j, Fin (l j + 1) → unitInterval) {B : ℝ} :
    let P j := Measure.pi (fun _ : Fin (N + 1) ↦ H[k].withDensity (ginibreSpectralHeatKernel k (t j)))
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let f (i b : Fin k) (r : Fin 2) (j : ℕ) (x : Fin (N + 1) → G[k]) :=
      crossoverSourceComplexReadout r (F j x i b)
    let M (j : ℕ) := Matrix.of (fun i b ↦ (⟨∫ x, f i b 0 j x ∂P j, ∫ x, f i b 1 j x ∂P j⟩ : ℂ))
    let X j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) := if h : N + 1 ≤ l j + 1 then
      a j • (F j (x ∘ ginibreCyclicWindowIndex h i) - M j)
      else 0
    (∀ᶠ j in atTop, ∀ i b r, MemLp (f i b r j) 2 (P j) ∧ variance (f i b r j) (P j) ≤ B) →
    (∀ p > 0, ∃ C ≥ 0, ∀ᶠ j in atTop, (ν j).real {x | C < ∑ i, ‖X j x i‖} ≤ p) →
    (∀ p > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧ (∀ v ∈ K, ∀ y, IsUnit (v y)) ∧
      ∀ᶠ j in atTop, (ν j).real {x | u j x ∉ K} ≤ p) →
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real
      {x | ε < ‖∑ i, u j x (s j i) * X j x i * (u j x (s j i))⁻¹‖}) atTop (𝓝 0) := by
  intro P ν f M X hMoment hTight hPath
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  refine tendsto_measureReal_crossoverSource_conjugated_sum_norm_gt ν (fun j ↦ l j + 1)
    (fun j x i ↦ u j x (s j i)) X hTight
    (exists_crossoverSource_mesh_of_tight_invertible_paths ν (fun j ↦ l j + 1) u s hPath) ?_
  intro S ε hε
  obtain ⟨D, hD, hN⟩ := exists_crossoverSource_l2Norm_le_entrywise k
  let A (j : ℕ) (i : Fin (l j + 1)) := decide (i ∈ S j)
  let Y j (x : Fin (l j + 1) → G[k]) := if h : N + 1 ≤ l j + 1 then
    a j • ∑ i : Fin (l j + 1), if A j i = true then F j (x ∘ ginibreCyclicWindowIndex h i) - M j else 0
    else 0
  have hY (j : ℕ) (x : Fin (l j + 1) → G[k]) : (∑ i ∈ S j, X j x i) = Y j x := by
    by_cases h : N + 1 ≤ l j + 1
    · simp only [X, Y, dite_eq_left h, ← Finset.smul_sum, A, decide_eq_true_eq]
      congr 1
      rw [← Finset.sum_filter]
      simp
    · simp only [X, Y, dite_eq_right h, Finset.sum_const_zero]
  have h := tendsto_measureReal_norm_crossoverSourceCompactMaskedMatrix_gt k N l t a ht hT hTime hl
    hScale A F hF hMoment (ε / D) (div_pos hε hD)
  change Tendsto (fun j ↦ (ν j).real {x | ε / D < ‖fun i b : Fin k ↦ Y j x i b‖}) atTop (𝓝 0) at h
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_) h
  refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
  have hx' : ε < ‖Y j x‖ := by rw [← hY]; exact hx
  have hLt := hx'.trans_le (hN (Y j x))
  exact (div_lt_iff₀ hD).mpr (by simpa only [mul_comm D] using hLt)

end NHBandPoisson
