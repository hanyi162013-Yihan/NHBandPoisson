module

public import NHBandPoisson.CrossoverSourceCompactPathTightness

/-! The compact trace-zero quadratic cancellation uses the cumulative
unitary frames at the grid. It applies to the raw heat interpolation
and to decoded interpolants with the same unitary-valued weak limit. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)
local notation "P[" k "]" => C(unitInterval, E[k])

set_option maxHeartbeats 3200000 in
theorem exists_tendsto_measureReal_norm_crossoverSourceCompactGridTraceZero_gt
    (k : ℕ) (hk : 0 < k) {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (γ : ∀ j, (Fin (l j + 1) → G[k]) → (Fin (l j + 1) → G[k]))
    (hγ : ∀ j, Measurable (γ j))
    (Q : ProbabilityMeasure P[k])
    (hQ : ∀ᵐ f ∂(Q : Measure P[k]), ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k)))
    (hWeak : Tendsto (fun j ↦
        let ν := ginibreSpectralHeatBridge k (t j) (l j)
        let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
        observationLaw ν ((measurable_crossoverCompactBridgeInterpolatedPath (l j)).comp (hγ j)))
        atTop (𝓝 Q))
    (D : M[k]) (hD : D.trace = 0) :
    ∃ e : ℝ, ∃ ζ : G[k] → M[k], 0 < e ∧ e ≤ δ ∧ Measurable ζ ∧
      (∀ u, ginibreAngularStepEnergy u < e → ζ u = ginibreHermitianLogNear u.val) ∧
      let Z (j : ℕ) (u : G[k]) := (Real.sqrt (t j))⁻¹ • ζ u
      let ν j := ginibreSpectralHeatBridge k (t j) (l j)
      let F j (x : Fin 2 → G[k]) := crossoverSourceAngularInverseQuadratic (Z j (x 0)) (Z j (x 1))
      let U j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) :=
        ginibreGroupIntervalProduct (γ j x) 0 i.val
      let Y j (x : Fin (l j + 1) → G[k]) := ∑ i : Fin (l j + 1),
        (U j x i).val * (if h : 2 ≤ l j + 1 then
          t j • F j (x ∘ ginibreCyclicWindowIndex h i) else 0) * (U j x i).valᴴ
      ∀ a > 0, Tendsto (fun j ↦ (ν j).real {x | a < ‖(D * Y j x).trace‖}) atTop (𝓝 0) := by
  let ν j := ginibreSpectralHeatBridge k (t j) (l j)
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  let g j (x : Fin (l j + 1) → G[k]) := crossoverCompactBridgeInterpolatedPath (l j) (γ j x)
  have hg (j : ℕ) : Measurable (g j) :=
    (measurable_crossoverCompactBridgeInterpolatedPath (l j)).comp (hγ j)
  let u j (x : Fin (l j + 1) → G[k]) := crossoverSourceCompactPathDecode (g j x)
  let p j (i : Fin (l j + 1)) := crossoverGridEndpoint (l j) i.castSucc
  let U j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) :=
    ginibreGroupIntervalProduct (γ j x) 0 i.val
  have hEq j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) :
      u j x (p j i) = (U j x i).val := by
    change crossoverSourceCompactMatrixDecode k
      (crossoverCompactBridgeInterpolatedPath (l j) (γ j x) (crossoverGridEndpoint (l j) i.castSucc)) = _
    rw [crossoverCompactBridgeInterpolatedPath_at_grid]
    exact crossoverSourceCompactMatrixDecode_unitary _
  have hInv j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) :
      (U j x i).val⁻¹ = (U j x i).valᴴ := by
    have hR : (U j x i).val * (U j x i).valᴴ = 1 := Unitary.mul_star_self_of_mem (U j x i).property
    exact Matrix.inv_eq_right_inv hR
  have hu j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) : IsUnit (u j x (p j i)) := by
    rw [hEq]
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact Matrix.isUnit_det_of_right_inverse (Unitary.mul_star_self_of_mem (U j x i).property)
  have hTight := exists_crossoverSourceCompact_tight_invertible_paths k ν g hg Q hWeak hQ
  obtain ⟨e, ζ, he, heδ, hζ, hLog, hAbove⟩ :=
    exists_tendsto_measureReal_norm_crossoverSourceCompactPathTraceZero_gt
      k hk hδ hR hT l hl t ht ht₀ hTime u p hu hTight D hD
  refine ⟨e, ζ, he, heδ, hζ, hLog, ?_⟩
  intro Z ν' F U' Y a ha
  simpa only [hEq, hInv, U', U, Y, F, ν', Z] using hAbove a ha

end NHBandPoisson
