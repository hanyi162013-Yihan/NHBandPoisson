module

public import NHBandPoisson.CrossoverCompactDecodedReferenceLimit
public import NHBandPoisson.GinibreSpectralBridgeNonlinearPhase

/-! The existing nonlinear angular chart supplies measurable
reconstructions that converge under the compact heat reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

set_option maxHeartbeats 5800000 in
theorem exists_crossoverCompactActualReferenceLimit (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) {T : ℝ} (hT : 0<T) :
    ∃ (P : ProbabilityMeasure C(unitInterval,E[k])) (δ : ℝ) (ζ : G[k]→M[k]),
      crossoverCompactBridgeHasSchedules k hT P ∧ 0<δ ∧ Measurable ζ ∧
      (∀ v,ginibreAngularStepEnergy v<δ → ζ v=ginibreHermitianLogNear v.val) ∧
      ∀ (l : ℕ→ℕ) (τ q : ℕ→ℝ) (hτ : ∀ n,0<τ n),
      (∀ n,1≤l n) → (∀ n,q n∈Icc 0 qMax) →
      Tendsto τ atTop (𝓝 0) → Tendsto (fun n ↦ (l n+1:ℝ)*τ n) atTop (𝓝 T) →
      let Ω (n : ℕ) := Fin (l n+1)→G[k]
      let p (n : ℕ) := (finRotate (l n+1)).symm
      let β (n : ℕ) := ginibreAngularIncrementWeight (q n)
      ∃ (ξ : ∀ n,Ω n→Fin (l n+1)→M[k]) (hξ : ∀ n x i,(ξ n x i).IsHermitian),
      (∀ n,Measurable (ξ n)) ∧
      (∀ n x,ginibreCyclicIncrementTransfer (p n) (β n) (1-β n) (ξ n x)=ζ∘x) ∧
      let γ (n : ℕ) (x : Ω n) (i : Fin (l n+1)) := ginibreHermitianExponential (ξ n x i) (hξ n x i)
      let μ (n : ℕ) : ProbabilityMeasure (Ω n) :=
        ⟨ginibreSpectralHeatBridge k (τ n) (l n),isProbabilityMeasure_ginibreSpectralHeatBridge k (hτ n) _⟩
      Tendsto (fun n ↦ (μ n).map (crossoverCompactBridgeInterpolatedPath (l n) ∘ γ n)) atTop (𝓝 P) := by
  obtain ⟨P,R,s,hP,hR,hs,H⟩ := exists_tendsto_crossoverCompactDecodedReferenceLaw k hk hq₀ hq₁ hT
  obtain ⟨B,b,D,hB,hb,hb',hD,HChart⟩ :=
    exists_ginibreSpectralHeatBridge_nonlinear_phase_le k hk hq₀ hq₁ hR hs
      (show 0<(1:ℝ) from zero_lt_one)
  obtain ⟨_,δ,_,ζ,_,hδ,_,_,hζ,hHerm,hCut,hExp,hZero,HChart⟩ := HChart 1 zero_lt_one
  refine ⟨P,δ,ζ,hP,hδ,hζ,fun v hv ↦ (hExp v hv).1,?_⟩
  intro l τ q hτ hL hq hStep hTime Ω p β
  have hAll (n : ℕ) := HChart (l n) (hL n) (q n) (hq n)
  choose ξ hξM hξ hTrans hMem _ _ using hAll
  let hH (n : ℕ) (x : Ω n) (i : Fin (l n+1)) := (hξ n x i).1
  refine ⟨ξ,hH,hξM,hTrans,?_⟩
  exact H hb.le hb' hD l τ q hτ hStep hTime (Eventually.of_forall hq) hδ (fun _ ↦ ζ)
    (fun n v ↦ ⟨hHerm v,hCut v⟩) (fun n v hv ↦ (hExp v hv).2) (fun n ↦ hZero)
    ξ hξM hH (fun n x i ↦ (hξ n x i).2) hTrans hMem

end NHBandPoisson
