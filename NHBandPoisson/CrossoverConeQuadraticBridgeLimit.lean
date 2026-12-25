module

public import NHBandPoisson.CrossoverConeRadialBridgePathLaw
public import NHBandPoisson.CrossoverNormalizedGramPathLimit
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! At every fixed rank the finite positive quadratic reference converges
to the identified heat bridge at the effective crossover time. This
includes the total reference mass and the normalized Gram and log-spectral
path readouts. -/

public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "G[" k "]" => C(unitInterval,Fin k → Fin k → ℂ)

theorem ginibreFrameQuadraticTangentMeasure_univ_lt_top_of_bulk
    (k l : ℕ) {q W : ℝ} (hq : 0≤q) (hq' : q<1) (hW : 0<W) :
    ginibreFrameQuadraticTangentMeasure k l q W univ < ⊤ := by
  have hδ : 0 < 1-q := sub_pos.mpr hq'
  have hδ' : 1-q ≤ 1 := sub_le_self _ hq
  obtain ⟨C,hC,hbound⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le
    (H := (l+1:ℝ)/W) hδ hδ' k
  exact (hbound hq (by ring_nf; exact le_rfl) hW le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)

private theorem crossoverQuadraticGramPath_eq_coneReadout (k : ℕ) :
    crossoverQuadraticGramPath k = crossoverCholeskyConeReadout k := by
  funext x
  apply ContinuousMap.ext
  intro t
  rfl

section GramMeasurable

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem measurable_crossoverNormalizedGramPath (k : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    Measurable (crossoverNormalizedGramPath k μ) := by
  let A := crossoverGramAverage k μ
  let B (P : G[k]) := (CFC.sqrt (A P))⁻¹
  let F (p : G[k] × M[k]) : G[k] :=
    ⟨fun t ↦ p.2 * Matrix.of (p.1 t) * p.2,
      (continuous_const.matrix_mul p.1.continuous).matrix_mul continuous_const⟩
  have hA : Measurable A := (continuous_crossoverGramAverage k μ).measurable
  have hI : Measurable (fun A : M[k] ↦ A⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hB : Measurable B := hI.comp (CFC.measurable_sqrt.comp hA)
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let E (q : (G[k] × M[k]) × unitInterval) : M[k] := Matrix.of (q.1.1 q.2)
    let M₀ (q : (G[k] × M[k]) × unitInterval) := q.1.2
    have hE : Continuous E := continuous_eval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hM : Continuous M₀ := continuous_snd.comp continuous_fst
    change Continuous (fun q ↦ M₀ q * E q * M₀ q)
    exact (hM.matrix_mul hE).matrix_mul hM
  change Measurable (F ∘ fun P ↦ (P,B P))
  exact hF.measurable.comp (measurable_id.prodMk hB)

end GramMeasurable

section Sequence

variable (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hδ : 0<δ)
  (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
  (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n,0<W n)
  (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))

include hδ hq hBulk hQL hL hW hτ hRatio

set_option maxHeartbeats 3000000 in
theorem tendsto_crossoverQuadraticFramePathMeasure_endpointBridge_zero {T : ℝ}
    (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (v : ℕ → ℝ) (k : ℕ)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤) :
    Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n))
      atTop (𝓝 (crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)).toFiniteMeasure) := by
  have hδ' : δ≤1 := by linarith only [hq 0,hBulk 0]
  have hq₀ : 0≤q₀ := ge_of_tendsto hQL (Eventually.of_forall hq)
  have hq₀' : q₀<1 := by
    have h : q₀≤1-δ := le_of_tendsto hQL (Eventually.of_forall hBulk)
    linarith only [h,hδ]
  have hF (j n : ℕ) : ginibreFrameQuadraticTangentMeasure j (l n) (q n) (W n) univ<⊤ :=
    ginibreFrameQuadraticTangentMeasure_univ_lt_top_of_bulk j (l n) (hq n)
      ((hBulk n).trans_lt (sub_lt_self _ hδ)) (hW n)
  obtain ⟨A,_,hA,hLim⟩ := exists_limit_crossoverWeightedCholeskyState q hq₀ hq₀' hδ hδ'
    hq hBulk hQL l hL W hW hτ hRatio hF hT hTime k
  have hEq : A = (crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)).toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    rw [hA]
    exact (toMeasure_crossoverCholeskyEndpointBridge_zero hT v k).symm
  rw [← hEq]
  exact hLim

theorem tendsto_crossoverQuadraticFramePathMeasure_mass_one {T : ℝ}
    (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (k : ℕ)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤) :
    Tendsto (fun n ↦ (crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).mass)
      atTop (𝓝 1) := by
  have h := tendsto_crossoverQuadraticFramePathMeasure_endpointBridge_zero q hδ hq hBulk hQL
    l hL W hW hτ hRatio hT hTime (fun _ ↦ 0) k hFin
  change Tendsto ((fun m : FiniteMeasure X[k+1] ↦ m.mass) ∘
    fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)) atTop (𝓝 1)
  simpa only [ProbabilityMeasure.mass_toFiniteMeasure] using
    (FiniteMeasure.continuous_mass.tendsto _).comp h

theorem tendsto_crossoverQuadraticFramePathMeasure_normalize_endpointBridge_zero {T : ℝ}
    (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (v : ℕ → ℝ) (k : ℕ)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤) :
    Tendsto (fun n ↦ (crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize)
      atTop (𝓝 (crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k))) := by
  let A := crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)
  have h := tendsto_crossoverQuadraticFramePathMeasure_endpointBridge_zero q hδ hq hBulk hQL
    l hL W hW hτ hRatio hT hTime v k hFin
  simpa only [ProbabilityMeasure.toFiniteMeasure_normalize_eq_self] using
    (FiniteMeasure.tendsto_normalize_of_tendsto h A.toFiniteMeasure_nonzero)

theorem tendsto_crossoverQuadraticGramPath_pinnedWeylConeBridge {T : ℝ}
    (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (k : ℕ)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤) :
    Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize).map
      (crossoverQuadraticGramPath (k+1))) atTop (𝓝 (crossoverPinnedWeylConeBridgeLaw hT k)) := by
  let v : ℕ → ℝ := fun _ ↦ 0
  have h := tendsto_crossoverQuadraticFramePathMeasure_normalize_endpointBridge_zero q hδ hq hBulk hQL
    l hL W hW hτ hRatio hT hTime v k hFin
  rw [crossoverQuadraticGramPath_eq_coneReadout, crossoverPinnedWeylConeBridgeLaw_eq_endpointBridge hT v k]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_crossoverCholeskyConeReadout (k+1))

theorem tendsto_crossoverQuadraticFrame_logSpectrum_pinnedWeylChamberBridge {T : ℝ}
    (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (k : ℕ)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤) :
    Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize).map
      (crossoverCholeskyConeSortedLogPath (k+1))) atTop (𝓝 (crossoverPinnedWeylChamberBridgePathLaw hT k)) := by
  let v : ℕ → ℝ := fun _ ↦ 0
  let A := crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)
  let F := crossoverCholeskyConeSortedLogPath (k+1)
  have hF := continuous_crossoverCholeskyConeSortedLogPath (k+1)
  have h := tendsto_crossoverQuadraticFramePathMeasure_normalize_endpointBridge_zero q hδ hq hBulk hQL
    l hL W hW hτ hRatio hT hTime v k hFin
  have hEq : A.map F = crossoverPinnedWeylChamberBridgePathLaw hT k := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,toMeasure_crossoverPinnedWeylChamberBridgePathLaw]
    unfold A
    rw [toMeasure_crossoverCholeskyEndpointBridge_zero]
  rw [← hEq]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hF

theorem tendsto_crossoverQuadraticNormalizedGramPath_pinnedWeylConeBridge {T : ℝ}
    (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (k : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤) :
    Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize).map
      (fun x ↦ crossoverNormalizedGramPath (k+1) μ (crossoverQuadraticGramPath (k+1) x)))
      atTop (𝓝 ((crossoverPinnedWeylConeBridgeLaw hT k).map (crossoverNormalizedGramPath (k+1) μ))) := by
  let v : ℕ → ℝ := fun _ ↦ 0
  let A := crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)
  let D := crossoverQuadraticGramPath (k+1)
  let N := crossoverNormalizedGramPath (k+1) μ
  have hD : Measurable D := (continuous_crossoverQuadraticGramPath (k+1)).measurable
  have hN : Measurable N := measurable_crossoverNormalizedGramPath (k+1) μ
  have hF : Continuous (N ∘ D) := continuous_crossoverQuadraticNormalizedGramPath (k+1) μ
  have h := tendsto_crossoverQuadraticFramePathMeasure_normalize_endpointBridge_zero q hδ hq hBulk hQL
    l hL W hW hτ hRatio hT hTime v k hFin
  let P : ProbabilityMeasure G[k+1] := crossoverPinnedWeylConeBridgeLaw hT k
  have hCone : P = A.map D := by
    unfold P A D
    rw [crossoverQuadraticGramPath_eq_coneReadout]
    exact crossoverPinnedWeylConeBridgeLaw_eq_endpointBridge hT v k
  have hEq : A.map (N ∘ D) = P.map N := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    have hMeasures : (P : Measure G[k+1]) = (A : Measure X[k+1]).map D :=
      (congrArg (fun B : ProbabilityMeasure G[k+1] ↦ (B : Measure G[k+1])) hCone).trans
        (ProbabilityMeasure.toMeasure_map A)
    rw [hMeasures,Measure.map_map hN hD]
  change Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize).map
    (N ∘ D)) atTop (𝓝 (P.map N))
  rw [← hEq]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hF

end Sequence

end NHBandPoisson
