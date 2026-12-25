module

public import NHBandPoisson.CrossoverSourceCompactChartOrbitalLimit
public import NHBandPoisson.CrossoverSourceCompactAnchoredPath
public import NHBandPoisson.CrossoverSourceCompactDecodedTube
public import NHBandPoisson.CrossoverSourceCompactWeightedEvents

/-! The physical quadratic orbital readout is stable under the same
clipped likelihood used by the actual compact angular chart. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l + 1) × (Fin k × Fin k) → ℝ)
local notation "P[" k "]" => C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k))

set_option maxHeartbeats 8500000 in
theorem exists_crossoverSourceCompact_heatChart_orbitalError_anchored
    (k : ℕ) (hk : 0 < k) {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ δ > (0 : ℝ), ∀ {T S m C e : ℝ}, 0 < T → 0 ≤ m → m < 1 → 0 < C → 0 < e →
      ∀ (l : ℕ → ℕ), Tendsto l atTop atTop →
      ∀ (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j), Tendsto t atTop (𝓝 0) → (∀ j, 0 < W j) →
      Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T) →
      Tendsto (fun j ↦ W j * t j) atTop (𝓝 S) →
      (∀ j, W j * (1 - q j) / 3 = (2 * t j)⁻¹) →
      (∀ j, q j ∈ Icc (0 : ℝ) qMax) →
      let L j := 1 + l j
      let Ω j := Fin (L j + 1) → G[k]
      let ν j := ginibreSpectralHeatBridge k (t j) (L j)
      let p (j : ℕ) := (finRotate (L j + 1)).symm
      let a j := ginibreAngularIncrementWeight (q j)
      ∀ (ζ : G[k] → M[k]), Measurable ζ →
      (∀ u, (ζ u).IsHermitian) →
      (∀ u, ginibreAngularStepEnergy u < e → ζ u = ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u) = u.val) →
      (∃ B ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ 40 η ∧ eLpNorm ζ 40 η ≤ ENNReal.ofReal (B * Real.sqrt t)) →
      ∀ (X : ∀ j, Ω j → V[k,L j]) (hX : ∀ j, Measurable (X j)),
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ δ) →
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) →
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤
        C * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) →
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let hγ (j : ℕ) : Measurable (γ j) := measurable_crossoverCompactDecodedChartIncrements.comp (hX j)
      let g j (x : Ω j) := crossoverCompactBridgeInterpolatedPath (L j) (γ j x)
      ∀ P : ProbabilityMeasure P[k],
      (∀ᵐ f ∂(P : Measure P[k]), ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k))) →
      Tendsto (fun j ↦
        let : IsProbabilityMeasure (ν j) := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
        observationLaw (ν j) ((measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j)))
        atTop (𝓝 P) →
      ∃ e₀ > 0, e₀ ≤ e ∧ ∀ e' : ℝ, 0 < e' → e' ≤ e₀ →
      ∀ (u₀ : G[k]) (D : M[k]) (ε : ℝ), 0 < ε →
      let A j : Set (Ω j) := {x | ∀ i, ginibreAngularStepEnergy (x i) < e'}
      let U j (x : Ω j) (i : Fin (L j+1)) := u₀ * ginibreGroupIntervalProduct (γ j x) 0 i.val
      let Y j (x : Ω j) :=
        (∑ i, (ginibreConjugatedSource D (U j x i) * (ginibreRingRadialAngularFactor (U j x) i)⁻¹ * Dᴴ).trace) /
          (L j + 1 : ℂ)
      let Z j (x : Ω j) := crossoverSourcePathIntegral
        (crossoverSourceCompactOrbitalReadout D (crossoverSourceCompactAnchoredPath u₀ (g j x)))
      let E j : Set (Ω j) := {x | x ∈ A j ∧ ε < ‖Y j x - Z j x‖}
      let w j := (A j).indicator (fun x : Ω j ↦ Real.exp
        (crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x))
      Tendsto (fun j ↦ (ν j).real (E j)) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ ∫ x in E j, w j x ∂ν j) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hClosure⟩ := exists_crossoverSourceCompactChart_closure k hqMax₀ hqMax
  refine ⟨δ, hδ, ?_⟩
  intro T S m C e hT hm₀ hm hC he l hl t W q ht ht₀ hW hTime hWidth hScale hq
    L Ω ν p a ζ hζ hHerm hLog hMom X hX hRadius hTr hMem γ hγ g P hP hWeak
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun j ↦ by unfold L; omega) hl
  have hTime' : Tendsto (fun j ↦ (L j + 1 : ℝ) * t j) atTop (𝓝 T) := by
    refine hTime.congr fun j ↦ ?_
    unfold L
    push_cast
    ring
  obtain ⟨e₀, B, he₀, he₀e, hB, hSq⟩ :=
    exists_eventually_integral_sq_crossoverCompactChartLikelihood_le k hk hT hqMax₀ hqMax hm₀ hm hC he
      L t W q ht ht₀ hW hTime' hL hWidth hScale hq ζ hζ hHerm hLog X hX hTr hMem
  refine ⟨e₀, he₀, he₀e, ?_⟩
  intro e' he' he'e u₀ D ε hε A U Y Z E w
  have hg (j : ℕ) : Measurable (g j) := (measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j)
  let u j (x : Ω j) := crossoverSourceCompactAnchoredPath u₀ (g j x)
  have hU (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) :
      u j x (crossoverGridEndpoint (L j) i.castSucc) = (U j x i).val := by
    exact crossoverSourceCompactAnchoredPath_at_grid u₀ (γ j x) i
  have hTight := exists_crossoverSourceCompactAnchored_tight_invertible_paths k u₀ ν g hg P hWeak hP
  have hTight' : ∀ d > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      ∀ᶠ j in atTop, (ν j).real {x | u j x ∉ K} ≤ d := by
    intro d hd
    obtain ⟨K,hK,_,hProb⟩ := hTight d hd
    exact ⟨K,hK,hProb⟩
  let ξ j (x : Ω j) := ginibreCyclicCoordinateMatrix (X j x)
  have hξ j (x : Ω j) (i : Fin (L j + 1)) : (ξ j x i).IsHermitian :=
    isHermitian_ginibreCyclicCoordinateMatrix (X j x) i
  have hClosed (j : ℕ) : ∀ᵐ x ∂ν j, x ∈ A j → ginibreOrderedFinProduct (γ j x) = 1 := by
    filter_upwards [ae_ginibreSpectralHeatBridge_product_one k (t j) (L j)] with x hx hA
    exact hClosure (L j) (q j) (hq j) (X j x) (hRadius j x) ζ x (fun _ ↦ hHerm _)
      (fun i ↦ (hLog _ ((hA i).trans_le (he'e.trans he₀e))).2) (hTr j x) hx
  obtain ⟨B₀, hB₀, hMom₀⟩ := hMom
  have hMax := tendsto_measureReal_crossoverSourceCompact_decodedMaxLog k hT hm₀ hm hC.le
    l t ht ht₀ hTime ζ hζ hB₀ hMom₀ ξ hMem
  have hRadiusT : Tendsto (fun j ↦ (C / (1 - m)) * crossoverCompactMovingLogRadius (t j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul (C / (1 - m))
  have hTube : ∀ d > 0, Tendsto (fun j ↦ (ν j).real
      {x | ∃ i, d < ‖fun a b : Fin k ↦ ξ j x i a b‖}) atTop (𝓝 0) := by
    intro d hd
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hMax
    filter_upwards [hRadiusT.eventually_le_const hd] with j hj
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨i,hi⟩
    exact ⟨i, (hj.trans_lt hi).trans_le (norm_le_ginibreMatrixOperatorNorm (ξ j x i))⟩
  have hProb : Tendsto (fun j ↦ (ν j).real (E j)) atTop (𝓝 0) :=
    tendsto_measureReal_norm_crossoverSourceCompactChart_orbitalError_gt_anchored ν u₀ D L hL A ξ hξ hTube u hTight'
      hClosed hU ε hε
  refine ⟨hProb, ?_⟩
  obtain ⟨hA,hWeight⟩ := hSq e' he' he'e
  have hw (j : ℕ) : Measurable (w j) := by
    apply Measurable.indicator _ (hA j)
    apply Measurable.exp
    exact measurable_crossoverCompactChartLogAmplitude_comp (t j) (W j) (q j) (X j) (fun x ↦ ζ ∘ x)
      id (hX j) (measurable_pi_iff.mpr fun _ ↦ hζ.comp (measurable_pi_apply _)) measurable_id (hTr j)
  have hw₀ (j : ℕ) (x : Ω j) : 0 ≤ w j x := by
    by_cases hx : x ∈ A j
    · simp only [w, Set.indicator_of_mem hx, Real.exp_nonneg]
    · simp only [w, Set.indicator_of_notMem hx, le_refl]
  exact tendsto_integral_crossoverSource_weighted_event_zero ν w hw hw₀ E hB.le hWeight hProb

set_option maxHeartbeats 8500000 in
theorem exists_crossoverSourceCompact_heatChart_orbitalError
    (k : ℕ) (hk : 0 < k) {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ δ > (0 : ℝ), ∀ {T S m C e : ℝ}, 0 < T → 0 ≤ m → m < 1 → 0 < C → 0 < e →
      ∀ (l : ℕ → ℕ), Tendsto l atTop atTop →
      ∀ (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j), Tendsto t atTop (𝓝 0) → (∀ j, 0 < W j) →
      Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T) →
      Tendsto (fun j ↦ W j * t j) atTop (𝓝 S) →
      (∀ j, W j * (1 - q j) / 3 = (2 * t j)⁻¹) →
      (∀ j, q j ∈ Icc (0 : ℝ) qMax) →
      let L j := 1 + l j
      let Ω j := Fin (L j + 1) → G[k]
      let ν j := ginibreSpectralHeatBridge k (t j) (L j)
      let p (j : ℕ) := (finRotate (L j + 1)).symm
      let a j := ginibreAngularIncrementWeight (q j)
      ∀ (ζ : G[k] → M[k]), Measurable ζ →
      (∀ u, (ζ u).IsHermitian) →
      (∀ u, ginibreAngularStepEnergy u < e → ζ u = ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u) = u.val) →
      (∃ B ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ 40 η ∧ eLpNorm ζ 40 η ≤ ENNReal.ofReal (B * Real.sqrt t)) →
      ∀ (X : ∀ j, Ω j → V[k,L j]) (hX : ∀ j, Measurable (X j)),
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ δ) →
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) →
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤
        C * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) →
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let hγ (j : ℕ) : Measurable (γ j) := measurable_crossoverCompactDecodedChartIncrements.comp (hX j)
      let g j (x : Ω j) := crossoverCompactBridgeInterpolatedPath (L j) (γ j x)
      ∀ P : ProbabilityMeasure P[k],
      (∀ᵐ f ∂(P : Measure P[k]), ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k))) →
      Tendsto (fun j ↦
        let : IsProbabilityMeasure (ν j) := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
        observationLaw (ν j) ((measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j)))
        atTop (𝓝 P) →
      ∃ e₀ > 0, e₀ ≤ e ∧ ∀ e' : ℝ, 0 < e' → e' ≤ e₀ →
      ∀ (D : M[k]) (ε : ℝ), 0 < ε →
      let A j : Set (Ω j) := {x | ∀ i, ginibreAngularStepEnergy (x i) < e'}
      let U j (x : Ω j) (i : Fin (L j+1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
      let Y j (x : Ω j) :=
        (∑ i, (ginibreConjugatedSource D (U j x i) * (ginibreRingRadialAngularFactor (U j x) i)⁻¹ * Dᴴ).trace) /
          (L j + 1 : ℂ)
      let Z j (x : Ω j) := crossoverSourcePathIntegral
        (crossoverSourceCompactOrbitalReadout D (crossoverSourceCompactPathDecode (g j x)))
      let E j : Set (Ω j) := {x | x ∈ A j ∧ ε < ‖Y j x - Z j x‖}
      let w j := (A j).indicator (fun x : Ω j ↦ Real.exp
        (crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x))
      Tendsto (fun j ↦ (ν j).real (E j)) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ ∫ x in E j, w j x ∂ν j) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,h⟩ := exists_crossoverSourceCompact_heatChart_orbitalError_anchored k hk hqMax₀ hqMax
  refine ⟨δ,hδ,?_⟩
  intro T S m C e hT hm₀ hm hC he l hl t W q ht ht₀ hW hTime hWidth hScale hq
    L Ω ν p a ζ hζ hHerm hLog hMom X hX hRadius hTr hMem γ hγ g P hP hWeak
  obtain ⟨e₀,he₀,he₀e,h⟩ := h hT hm₀ hm hC he l hl t W q ht ht₀ hW hTime hWidth hScale hq
    ζ hζ hHerm hLog hMom X hX hRadius hTr hMem P hP hWeak
  refine ⟨e₀,he₀,he₀e,?_⟩
  intro e' he' he'e D ε hε
  simpa only [one_mul,crossoverSourceCompactAnchoredPath_one] using h e' he' he'e 1 D ε hε

end NHBandPoisson
