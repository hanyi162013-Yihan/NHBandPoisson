module

public import NHBandPoisson.CrossoverBulkPositiveReferencePathTests
public import NHBandPoisson.CrossoverConeQuadraticBridgeLimit

/-! The finite positive reference in bulk path tests is the canonical
zero-endpoint Cholesky probability law at the effective time. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "State[" k "]" =>
  C(unitInterval,Fin (k+1)→ℝ)×C(unitInterval,Fin (k+1)→Fin (k+1)→ℂ)

theorem crossoverBulkPositiveReference_eq_endpointBridge
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQ : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {T : ℝ} (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T)
    (A : FiniteMeasure State[k])
    (hLimit : ∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤,
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)) atTop (𝓝 A)) :
    A=(crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)).toFiniteMeasure := by
  have hFin (n : ℕ) : ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤ :=
    ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ₁ (hq n) (hBulk n) (hW n)
  exact tendsto_nhds_unique (hLimit hFin)
    (tendsto_crossoverQuadraticFramePathMeasure_endpointBridge_zero q hδ hq hBulk hQ
      l hl W hW hτ hRatio hT hTime (fun _ ↦ 0) k hFin)

end NHBandPoisson
