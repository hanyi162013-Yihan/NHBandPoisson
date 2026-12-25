module

public import NHBandPoisson.CrossoverQuadraticFramePathLimit
public import NHBandPoisson.CrossoverQuadraticArrayReturn

/-! At each fixed rank, the finite positive quadratic frame measures
have a nonzero weak limit. Their normalizations converge to the
normalization of that same limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

theorem exists_limit_crossoverQuadraticFramePathMeasure
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (k : ℕ) :
    ∃ A : FiniteMeasure X[k+1], A≠0 ∧
      ∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤,
      (Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)) atTop (𝓝 A)) ∧
      (Tendsto (fun n ↦ (crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize)
        atTop (𝓝 A.normalize)) := by
  have hStep (j n : ℕ) (h : ginibreFrameQuadraticTangentMeasure j (l n) (q n) (W n) univ<⊤)
      (h' : ginibreFrameQuadraticTangentMeasure (j+1) (l n) (q n) (W n) univ<⊤)
      (hI : Integrable (Prod.snd : X[j+2]×ℝ→ℝ)
        (crossoverQuadraticArrayProposal j (l n) (q n) (W n) h:Measure (X[j+2]×ℝ))) :=
    crossoverQuadraticFramePathMeasure_eq_weightedProposal j (l n) (hq n) hδ hδ' (hBulk n) (hW n) h h' hI
  obtain ⟨A,hA,h⟩ := exists_limit_crossoverQuadraticFramePathMeasure_of_rankStep
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio hStep k
  exact ⟨A,hA,fun hFin ↦ ⟨h hFin,FiniteMeasure.tendsto_normalize_of_tendsto (h hFin) hA⟩⟩

end NHBandPoisson
