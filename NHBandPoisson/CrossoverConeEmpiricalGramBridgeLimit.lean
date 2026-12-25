module

public import NHBandPoisson.CrossoverConeQuadraticBridgeLimit
public import NHBandPoisson.CrossoverPhysicalSampledDeterminant
public import NHBandPoisson.WeakObservationMovingReadout
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! The finite physical Gram readout uses the empirical matrix mean.
Under the positive quadratic reference it converges to the actual pinned
heat bridge normalized by its continuum matrix mean. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "G[" k "]" => C(unitInterval,Fin k → Fin k → ℂ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × G[k]

theorem crossoverSourceContinuousGramAverage_eq_volume {k : ℕ} (p : G[k]) :
    crossoverSourceContinuousGramAverage p = crossoverGramAverage k volume p := by
  ext i j
  let f (t : ℝ) := p (Set.projIcc 0 1 zero_le_one t) i j
  change (∫ t in (0:ℝ)..1, f t) = ∫ t : unitInterval, p t i j
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  rw [← unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe f]
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    dsimp only [f,Function.comp_apply]
    rw [Set.projIcc_of_mem _ t.property]

theorem crossoverSourceGramCongruencePath_continuousMean_eq_volume {k : ℕ} (p : G[k]) :
    (crossoverSourceGramCongruencePath (crossoverSourceContinuousGramAverage p) p : G[k]) =
      crossoverNormalizedGramPath k volume p := by
  rw [crossoverSourceContinuousGramAverage_eq_volume]
  let B := (CFC.sqrt (crossoverGramAverage k volume p))⁻¹
  have hS : (CFC.sqrt (crossoverGramAverage k volume p)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _))
  have hB : Bᴴ = B := hS.inv
  apply ContinuousMap.ext
  intro t
  change B * (Matrix.of (p t)) * Bᴴ = B * (Matrix.of (p t)) * B
  rw [hB]

private theorem crossoverQuadraticGramPath_eq_coneReadout_pi (k : ℕ) :
    crossoverQuadraticGramPath k = crossoverCholeskyConeReadout k := by
  funext x
  apply ContinuousMap.ext
  intro t
  rfl

private theorem continuous_crossoverPositiveGramPath_forget {k : ℕ} :
    Continuous (fun p : CrossoverPositiveGramPath k ↦ (p.val : G[k])) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).matrix_elem i j

set_option maxHeartbeats 3300000 in
theorem tendsto_crossoverQuadraticFramePhysicalGram_pinnedWeylConeBridge
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hδ : 0<δ)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {T : ℝ} (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (k : ℕ)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) Set.univ<⊤) :
    Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize).map
      (fun x ↦ ((crossoverPhysicalStateGram (k:=k+1) (l n) x).val : G[k+1])))
      atTop (𝓝 ((crossoverPinnedWeylConeBridgeLaw hT k).map (crossoverNormalizedGramPath (k+1) volume))) := by
  let v : ℕ → ℝ := fun _ ↦ 0
  let A := crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)
  let D := crossoverQuadraticGramPath (k+1)
  let N := crossoverNormalizedGramPath (k+1) volume
  let P : ProbabilityMeasure G[k+1] := crossoverPinnedWeylConeBridgeLaw hT k
  let E (p : CrossoverPositiveGramPath (k+1)) : G[k+1] := p.val
  let H (n : ℕ) (x : X[k+1]) := E (crossoverPhysicalStateGram (k:=k+1) (l n) x)
  let G₀ (x : X[k+1]) := E (crossoverPhysicalLimitGram x)
  have hE : Continuous E := continuous_crossoverPositiveGramPath_forget
  have hH (n : ℕ) : Measurable (H n) :=
    (hE.comp (continuous_crossoverPhysicalStateGram (k:=k+1) (l n))).measurable
  have hG₀ : Measurable G₀ :=
    (hE.comp (continuous_crossoverPhysicalLimitGram (k:=k+1))).measurable
  have h := tendsto_crossoverQuadraticFramePathMeasure_normalize_endpointBridge_zero q hδ hq hBulk hQL
    l hL W hW hτ hRatio hT hTime v k hFin
  have hMove (x : X[k+1]) (y : ℕ → X[k+1]) (hy : Tendsto y atTop (𝓝 x)) :
      Tendsto (fun n ↦ H n (y n)) atTop (𝓝 (G₀ x)) :=
    (hE.tendsto _).comp (tendsto_crossoverPhysicalStateGram_varying l hL y x hy)
  have hOut := tendsto_probabilityMeasure_map_of_ae_movingReadout _ A hH hG₀ h
    (ae_of_all _ hMove)
  have hG : G₀ = N ∘ D := by
    funext x
    change (crossoverSourceGramCongruencePath (crossoverSourceContinuousGramAverage (D x)) (D x) : G[k+1]) = N (D x)
    exact crossoverSourceGramCongruencePath_continuousMean_eq_volume (D x)
  have hCone : P = A.map D := by
    unfold P A D
    rw [crossoverQuadraticGramPath_eq_coneReadout_pi]
    exact crossoverPinnedWeylConeBridgeLaw_eq_endpointBridge hT v k
  have hD : Measurable D := (continuous_crossoverQuadraticGramPath (k+1)).measurable
  have hN : Measurable N := measurable_crossoverNormalizedGramPath (k+1) volume
  have hEq : A.map G₀ = P.map N := by
    rw [hG]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    have hMeasures : (P : Measure G[k+1]) = (A : Measure X[k+1]).map D :=
      (congrArg (fun B : ProbabilityMeasure G[k+1] ↦ (B : Measure G[k+1])) hCone).trans
        (ProbabilityMeasure.toMeasure_map A)
    rw [hMeasures,Measure.map_map hN hD]
  change Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize).map (H n))
    atTop (𝓝 (P.map N))
  rwa [hEq] at hOut

end NHBandPoisson
