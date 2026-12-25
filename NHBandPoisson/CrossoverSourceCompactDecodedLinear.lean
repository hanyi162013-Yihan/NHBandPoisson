module

public import NHBandPoisson.CrossoverSourceCompactLinearContraction
public import NHBandPoisson.CrossoverSourceCompactAnchoredPath

/-! The physical nonzero-center angular quadratic source cancels for
the decoded cyclic inverse and its cumulative unitary frames. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "P[" k "]" => C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k))

set_option maxHeartbeats 6200000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactDecodedLinear_gt_anchored
    (k : ℕ) (hk : 0 < k) {T qMax m A : ℝ} (hT : 0 < T)
    (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) (hm₀ : 0 ≤ m) (hm : m < 1) (hA : 0 < A)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (q : ℕ → ℝ) (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) (hHerm : ∀ v, (ζ v).IsHermitian)
    (hConj : ∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ)
    (hMom : open scoped Matrix.Norms.Operator in ∀ n : ℕ, 0 < n → ∃ C ≥ 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ (n : ℝ≥0∞) η ∧ eLpNorm ζ (n : ℝ≥0∞) η ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    let L j := 1 + l j
    let Ω j := Fin (L j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) : Fin (L j + 1) → Fin (L j + 1) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    let b j := 1 - a j
    ∀ (ξ : ∀ j, Ω j → Fin (L j + 1) → M[k]),
    (∀ j x, ginibreCyclicIncrementTransfer (p j) (a j) (b j) (ξ j x) = ζ ∘ x) →
    (open scoped Matrix.Norms.Operator in ∀ j x i, ‖ξ j x i‖ ≤
      A * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) →
    ∀ (γ : ∀ j, Ω j → Fin (L j + 1) → G[k]) (hγ : ∀ j, Measurable (γ j))
      (P : ProbabilityMeasure P[k]),
    (∀ᵐ f ∂(P : Measure P[k]), ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k))) →
    Tendsto (fun j ↦
      let : IsProbabilityMeasure (ν j) := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
      observationLaw (ν j) ((measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j)))
      atTop (𝓝 P) →
    ∀ (u₀ : G[k]) (D : M[k]), D.trace = 0 → ∀ (c w : ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ᶠ j in atTop, ‖c j‖ ≤ B ∧ ‖w j‖ ≤ B) →
    let U j (x : Ω j) (i : Fin (L j + 1)) := u₀ * ginibreGroupIntervalProduct (γ j x) 0 i.val
    let Q j (x : Ω j) (i : Fin (L j + 1)) := crossoverSourceAngularInverseQuadratic (ξ j x (p j i)) (ξ j x i)
    let F j (x : Ω j) := w j * ∑ i, (ginibreMicroscopicLinearSource (c j) D (U j x i) * Q j x i).trace
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖F j x‖}) atTop (𝓝 0) := by
  intro L Ω ν p a b ξ hTr hMem γ hγ P hP hWeak u₀ D hD c w B hB hBound U Q F
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  let g (j : ℕ) (x : Ω j) := crossoverCompactBridgeInterpolatedPath (L j) (γ j x)
  have hg (j : ℕ) : Measurable (g j) :=
    (measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j)
  let u (j : ℕ) (x : Ω j) := crossoverSourceCompactAnchoredPath u₀ (g j x)
  let s (j : ℕ) (i : Fin (L j + 1)) := crossoverGridEndpoint (L j) i.castSucc
  have hU (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) : u j x (s j i) = (U j x i).val := by
    exact crossoverSourceCompactAnchoredPath_at_grid u₀ (γ j x) i
  have hInv (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) : (U j x i).val⁻¹ = (U j x i).valᴴ :=
    Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem (U j x i).property)
  have hu (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) : IsUnit (u j x (s j i)) := by
    rw [hU]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Unitary.mul_star_self_of_mem (U j x i).property))
  have hTight := exists_crossoverSourceCompactAnchored_tight_invertible_paths k u₀ ν g hg P hWeak hP
  let X j (x : Ω j) := (D * ∑ i, (U j x i).val * Q j x i * (U j x i).valᴴ).trace
  let Y j (x : Ω j) := (Dᴴ * ∑ i, Q j x i).trace
  have hX : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖X j x‖}) atTop (𝓝 0) := by
    intro ε hε
    have h := tendsto_measureReal_norm_crossoverSourceCompactDecodedTraceZero_gt
      k hk hT hqMax₀ hqMax hm₀ hm hA l hl t ht ht₀ hTime q hq ζ hζ hHerm hConj hMom
      ξ hTr hMem u s hu hTight D hD ε hε
    simpa only [X, Q, hU, hInv] using h
  let v : C(unitInterval, M[k]) := ContinuousMap.const _ 1
  have hV (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) : IsUnit (v (s j i)) := by
    change IsUnit (1 : M[k])
    exact isUnit_one
  have hVTight (z : ℝ) (hz : 0 < z) : ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      (∀ f ∈ K, ∀ y, IsUnit (f y)) ∧ ∀ᶠ j in atTop, (ν j).real {x : Ω j | v ∉ K} ≤ z := by
    refine ⟨{v}, isCompact_singleton, ?_, .of_forall fun j ↦ ?_⟩
    · intro f hf y
      rw [mem_singleton_iff.mp hf]
      exact isUnit_one
    · have hEmpty : {x : Ω j | v ∉ ({v} : Set C(unitInterval, M[k]))} = ∅ := by ext x; simp
      rw [hEmpty, measureReal_empty]
      exact hz.le
  have hY : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖Y j x‖}) atTop (𝓝 0) := by
    intro ε hε
    have h := tendsto_measureReal_norm_crossoverSourceCompactDecodedTraceZero_gt
      k hk hT hqMax₀ hqMax hm₀ hm hA l hl t ht ht₀ hTime q hq ζ hζ hHerm hConj hMom
      ξ hTr hMem (fun _ _ ↦ v) s hV hVTight Dᴴ (by rw [Matrix.trace_conjTranspose, hD, star_zero]) ε hε
    simpa only [Y, Q, v, ContinuousMap.const_apply, inv_one, Matrix.one_mul, Matrix.mul_one] using h
  let c₁ j := w j * star (c j)
  let c₂ j := w j * c j
  have hC : ∀ᶠ j in atTop, ‖c₁ j‖ ≤ B^2 ∧ ‖c₂ j‖ ≤ B^2 := by
    filter_upwards [hBound] with j hj
    simp only [c₁, c₂, norm_mul, norm_star, pow_two]
    exact ⟨mul_le_mul hj.2 hj.1 (norm_nonneg _) hB, mul_le_mul hj.2 hj.1 (norm_nonneg _) hB⟩
  intro ε hε
  have h := tendsto_measureReal_norm_crossoverSource_linearCombination_gt ν X Y c₁ c₂ (sq_nonneg B) hC hX hY ε hε
  apply h.congr
  intro j
  congr 1
  ext x
  have hSum := sum_trace_ginibreMicroscopicLinearSource_eq_trace_averages (c j) D hD (U j x) (Q j x) 0
  simp only [zero_smul, sub_zero] at hSum
  have hEq : F j x = c₁ j * X j x + c₂ j * Y j x := by
    unfold F
    rw [hSum]
    unfold c₁ c₂ X Y
    ring
  simp only [Set.mem_ofPred_eq, hEq]

set_option maxHeartbeats 6200000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactDecodedLinear_gt
    (k : ℕ) (hk : 0 < k) {T qMax m A : ℝ} (hT : 0 < T)
    (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) (hm₀ : 0 ≤ m) (hm : m < 1) (hA : 0 < A)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (q : ℕ → ℝ) (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) (hHerm : ∀ v, (ζ v).IsHermitian)
    (hConj : ∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ)
    (hMom : open scoped Matrix.Norms.Operator in ∀ n : ℕ, 0 < n → ∃ C ≥ 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ (n : ℝ≥0∞) η ∧ eLpNorm ζ (n : ℝ≥0∞) η ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    let L j := 1 + l j
    let Ω j := Fin (L j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) : Fin (L j + 1) → Fin (L j + 1) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    let b j := 1 - a j
    ∀ (ξ : ∀ j, Ω j → Fin (L j + 1) → M[k]),
    (∀ j x, ginibreCyclicIncrementTransfer (p j) (a j) (b j) (ξ j x) = ζ ∘ x) →
    (open scoped Matrix.Norms.Operator in ∀ j x i, ‖ξ j x i‖ ≤
      A * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) →
    ∀ (γ : ∀ j, Ω j → Fin (L j + 1) → G[k]) (hγ : ∀ j, Measurable (γ j))
      (P : ProbabilityMeasure P[k]),
    (∀ᵐ f ∂(P : Measure P[k]), ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k))) →
    Tendsto (fun j ↦
      let : IsProbabilityMeasure (ν j) := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
      observationLaw (ν j) ((measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j)))
      atTop (𝓝 P) →
    ∀ (D : M[k]), D.trace = 0 → ∀ (c w : ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ᶠ j in atTop, ‖c j‖ ≤ B ∧ ‖w j‖ ≤ B) →
    let U j (x : Ω j) (i : Fin (L j + 1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
    let Q j (x : Ω j) (i : Fin (L j + 1)) := crossoverSourceAngularInverseQuadratic (ξ j x (p j i)) (ξ j x i)
    let F j (x : Ω j) := w j * ∑ i, (ginibreMicroscopicLinearSource (c j) D (U j x i) * Q j x i).trace
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖F j x‖}) atTop (𝓝 0) := by
  intro L Ω ν p a b ξ hTr hMem γ hγ P hP hWeak D hD c w B hB hBound
  have h := tendsto_measureReal_norm_crossoverSourceCompactDecodedLinear_gt_anchored
    k hk hT hqMax₀ hqMax hm₀ hm hA l hl t ht ht₀ hTime q hq ζ hζ hHerm hConj hMom
    ξ hTr hMem γ hγ P hP hWeak 1 D hD c w B hB hBound
  simpa only [one_mul] using h

end NHBandPoisson
