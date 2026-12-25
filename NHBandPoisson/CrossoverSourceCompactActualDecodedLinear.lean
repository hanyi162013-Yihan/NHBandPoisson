module

public import NHBandPoisson.CrossoverSourceCompactDecodedLinear
public import NHBandPoisson.CrossoverCompactDecodedReferenceLimit
public import NHBandPoisson.CrossoverCompactChartDecodedPath
public import NHBandPoisson.CrossoverSourceCompactWeightedEvents

/-! A single actual regular chart supplies the nonlinear decoded
angular source cancellation and the square-integrable likelihood. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "," l "]" => (Fin (l + 1) × (Fin k × Fin k) → ℝ)

set_option maxHeartbeats 8200000 in
theorem exists_crossoverSourceCompact_actualDecodedLinear
    (k : ℕ) (hk : 0 < k) {T S qMax : ℝ} (hT : 0 < T)
    (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ j, 0 < W j)
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (hWidth : Tendsto (fun j ↦ W j * t j) atTop (𝓝 S))
    (hHeatScale : ∀ j, W j * (1 - q j) / 3 = (2 * t j)⁻¹)
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax) :
    let L j := 1 + l j
    let Ω j := Fin (L j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    ∃ (e : ℝ) (ζ : G[k] → M[k]) (X : ∀ j, Ω j → V[k,L j]),
      0 < e ∧ Measurable ζ ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u < e → ζ u = ginibreHermitianLogNear u.val) ∧
      (∀ j, Measurable (X j)) ∧
      (∀ j x, ginibreCyclicIncrementTransfer (p j) (a j) (1 - a j)
        (ginibreCyclicCoordinateMatrix (X j x)) = ζ ∘ x) ∧
      ∀ (D : M[k]), D.trace = 0 → ∀ (c w : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ᶠ j in atTop, ‖c j‖ ≤ B ∧ ‖w j‖ ≤ B) →
      let ξ j (x : Ω j) := ginibreCyclicCoordinateMatrix (X j x)
      let U j (x : Ω j) (i : Fin (L j + 1)) :=
        ginibreGroupIntervalProduct (crossoverCompactDecodedChartIncrements (X j x)) 0 i.val
      let Q j (x : Ω j) (i : Fin (L j + 1)) := crossoverSourceAngularInverseQuadratic (ξ j x (p j i)) (ξ j x i)
      let F j (x : Ω j) := w j * ∑ i, (ginibreMicroscopicLinearSource (c j) D (U j x i) * Q j x i).trace
      ∀ ε > 0,
        Tendsto (fun j ↦ (ν j).real {x | ε < ‖F j x‖}) atTop (𝓝 0) ∧
        ∀ e' : ℝ, 0 < e' → e' ≤ e →
        let A j : Set (Ω j) := {x | ∀ i, ginibreAngularStepEnergy (x i) < e'}
        let Z j (x : Ω j) := crossoverCompactChartLogAmplitude (t j) (W j) (q j) (X j x) (ζ ∘ x) x
        Tendsto (fun j ↦ ∫ x in {x | ε < ‖F j x‖}, (A j).indicator (Real.exp ∘ Z j) x ∂ν j) atTop (𝓝 0) := by
  intro L Ω ν p a
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun j ↦ by unfold L; omega) hl
  have hTime' : Tendsto (fun j ↦ (L j + 1 : ℝ) * t j) atTop (𝓝 T) := by
    refine hTime.congr fun j ↦ ?_
    unfold L
    push_cast
    ring
  obtain ⟨P, R, s, hP, hR, hs, hDecoded⟩ := exists_tendsto_crossoverCompactDecodedReferenceLaw k hk hqMax₀ hqMax hT
  obtain ⟨P₀, hP₀, hSupport, _⟩ := exists_crossoverCompactBridgeLoopLimit k hk hT
  have heq : P₀ = P := eq_of_crossoverCompactBridgeHasSchedules k hT hP₀ hP
  have hSupport' : ∀ᵐ f ∂(P : Measure C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k))),
      ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k)) := by
    rw [← heq]
    exact hSupport.mono fun _ hf ↦ hf.1
  obtain ⟨r, s₀, m, C, _, hrR, hs₀, hm₀, hm, hC, hInv⟩ :=
    exists_ginibreCyclicChartInverseMap k hk hqMax₀ hqMax hR
  obtain ⟨u, hu, hConj⟩ := exists_crossoverSourceCompactLog_conj_radius k
  let S₀ := min s₀ (min s u)
  have hS₀ : 0 < S₀ := lt_min hs₀ (lt_min hs hu)
  obtain ⟨e₀, ζ, he₀, _, hζ, _, hHerm, hLog, hZero, hCut, hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk 1 S₀ zero_lt_one hS₀
  have hCut₀ (v : G[k]) : ‖ζ v‖ ≤ s₀ := (hCut v).trans (min_le_left _ _)
  have hCutS (v : G[k]) : ‖ζ v‖ ≤ s := (hCut v).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hConj' := hConj e₀ ζ hLog hZero (fun v ↦ (hCut v).trans ((min_le_right _ _).trans (min_le_right _ _)))
  choose X₀ hX₀ hInv₀ using fun j ↦ hInv (L j) (q j) (hq j)
  let B₀ j : Set (Fin (L j + 1) → M[k]) := {z | ∀ i, (z i).IsHermitian ∧ ‖z i‖ ≤ s₀}
  let z j (x : Ω j) : B₀ j := ⟨ζ ∘ x, fun i ↦ ⟨hHerm _, hCut₀ _⟩⟩
  let X j (x : Ω j) := X₀ j (z j x)
  have hX (j : ℕ) : Measurable (X j) := by
    let : OpensMeasurableSpace (Fin (L j + 1) → M[k]) :=
      inferInstanceAs (OpensMeasurableSpace (Fin (L j + 1) → Fin k → Fin k → ℂ))
    let : OpensMeasurableSpace (B₀ j) := Subtype.opensMeasurableSpace _
    apply (hX₀ j).measurable.comp
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  let ξ j (x : Ω j) := ginibreCyclicCoordinateMatrix (X j x)
  have hTr (j : ℕ) (x : Ω j) : ginibreCyclicIncrementTransfer (p j) (a j) (1-a j) (ξ j x) = ζ ∘ x :=
    (hInv₀ j (z j x)).2.2.2.1
  have hTr' (j : ℕ) (x : Ω j) :
      ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) = ginibreCyclicCoordinateEncode (ζ ∘ x) :=
    (hInv₀ j (z j x)).2.1
  have hBound (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) : ‖ξ j x i‖ ≤ R :=
    ((hInv₀ j (z j x)).1 i).trans hrR
  have hMem (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) :
      ‖ξ j x i‖ ≤ C * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i :=
    (hInv₀ j (z j x)).2.2.2.2.1 i
  have hξ (j : ℕ) : Measurable (ξ j) := measurable_pi_iff.mpr fun i ↦
    (((ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous).measurable).comp
      (hX j)
  let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
  have hγ (j : ℕ) : Measurable (γ j) := measurable_crossoverCompactDecodedChartIncrements.comp (hX j)
  have hWeak : Tendsto (fun j ↦ observationLaw (ν j)
      ((measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j))) atTop (𝓝 P) :=
    hDecoded hm₀.le hm hC L t q ht ht₀ hTime' (.of_forall hq) he₀ (fun _ ↦ ζ)
      (fun _ v ↦ ⟨hHerm v, hCutS v⟩) (fun _ v hv ↦ (hLog v hv).2) (fun _ ↦ hZero)
      ξ hξ (fun j x i ↦ isHermitian_ginibreCyclicCoordinateMatrix (X j x) i) hBound hTr hMem
  obtain ⟨e, Cw, he, he₁, hCw, hLikelihood⟩ :=
    exists_eventually_integral_sq_crossoverCompactChartLikelihood_le k hk hT hqMax₀ hqMax hm₀.le hm hC he₀
      L t W q ht ht₀ hW hTime' hL hWidth hHeatScale hq ζ hζ hHerm hLog X hX hTr' hMem
  refine ⟨e, ζ, X, he, hζ, hHerm, fun v hv ↦ (hLog v (hv.trans_le he₁)).1, hX, hTr, ?_⟩
  intro D hD c w B hB hCoeff ξ' U Q F ε hε
  have hProb : Tendsto (fun j ↦ (ν j).real {x | ε < ‖F j x‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_crossoverSourceCompactDecodedLinear_gt
      k hk hT hqMax₀ hqMax hm₀.le hm hC l hl t ht ht₀ hTime q hq ζ hζ hHerm hConj'
      (fun n hn ↦ let ⟨A, hA, H⟩ := hMom n hn; ⟨A, hA.le, fun t ht ht' ↦ (H t ht ht').2⟩)
      ξ hTr hMem γ hγ P hSupport' hWeak D hD c w B hB hCoeff ε hε
  refine ⟨hProb, ?_⟩
  intro e' he' he'₁ A Z
  obtain ⟨hA, hSq⟩ := hLikelihood e' he' he'₁
  let f j := (A j).indicator (Real.exp ∘ Z j)
  have hf (j : ℕ) : Measurable (f j) := by
    apply Measurable.indicator _ (hA j)
    apply Measurable.exp
    exact measurable_crossoverCompactChartLogAmplitude_comp (t j) (W j) (q j) (X j) (fun x ↦ ζ ∘ x)
      id (hX j) (measurable_pi_iff.mpr fun _ ↦ hζ.comp (measurable_pi_apply _)) measurable_id (hTr' j)
  have hNonneg (j : ℕ) (x : Ω j) : 0 ≤ f j x := by
    by_cases hx : x ∈ A j
    · simpa only [f, Set.indicator_of_mem hx, Function.comp_apply] using Real.exp_nonneg (Z j x)
    · simp only [f, Set.indicator_of_notMem hx, le_refl]
  exact tendsto_integral_crossoverSource_weighted_event_zero ν f hf hNonneg
    (fun j ↦ {x | ε < ‖F j x‖}) hCw.le hSq hProb

end NHBandPoisson
