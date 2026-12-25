module

public import NHBandPoisson.CrossoverCenterCompactChartAgreement
public import NHBandPoisson.CrossoverCompactBridgeLogLikelihoodLimit

/-! Two admissible moving-bulk decoders give the same compact
log likelihood with probability tending to one. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (J[l]×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 6500000 in
theorem CrossoverTendstoInProbability.compactChartLogAmplitude_congr
    (k : ℕ) (hk : 0<k) {T qMax : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (t W q : ℕ→ℝ)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ζ₁ ζ₂ : G[k]→M[k]) (Z₁ Z₂ : ∀ n,(J[l n]→G[k])→V[k,l n])
    {δ₁ δ₂ m₁ m₂ A₁ A₂ : ℝ}
    (hδ₁ : 0<δ₁) (hδ₂ : 0<δ₂)
    (hm₁₀ : 0≤m₁) (hm₁ : m₁<1) (hA₁ : 0<A₁) (hm₂₀ : 0≤m₂) (hm₂ : m₂<1) (hA₂ : 0<A₂)
    (hLog₁ : ∀ u,ginibreAngularStepEnergy u<δ₁ → ζ₁ u=ginibreHermitianLogNear u.val)
    (hLog₂ : ∀ u,ginibreAngularStepEnergy u<δ₂ → ζ₂ u=ginibreHermitianLogNear u.val)
    (hTr₁ : ∀ n (x : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (Z₁ n x)=ginibreCyclicCoordinateEncode (ζ₁ ∘ x))
    (hTr₂ : ∀ n (x : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (Z₂ n x)=ginibreCyclicCoordinateEncode (ζ₂ ∘ x))
    (hMem₁ : ∀ n (x : J[l n]→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (Z₁ n x) i‖≤
        A₁*ginibreGeometricMemory (finRotate (l n+1)).symm m₁ (fun j ↦ ‖ζ₁ (x j)‖) i)
    (hMem₂ : ∀ n (x : J[l n]→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (Z₂ n x) i‖≤
        A₂*ginibreGeometricMemory (finRotate (l n+1)).symm m₂ (fun j ↦ ‖ζ₂ (x j)‖) i)
    {c : ℝ} :
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    CrossoverTendstoInProbability ν
      (fun n x ↦ crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z₁ n x) (ζ₁ ∘ x) x) c →
    CrossoverTendstoInProbability ν
      (fun n x ↦ crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z₂ n x) (ζ₂ ∘ x) x) c := by
  intro ν hC
  obtain ⟨ε,hε,_,_,hEq⟩ := exists_crossoverCompactCharts_eq_on_small_steps
    k hk hqMax₀ hqMax₁ l q hq ζ₁ ζ₂ Z₁ Z₂
    hδ₁ hδ₂ hm₁₀ hm₁ hA₁ hm₂₀ hm₂ hA₂ hLog₁ hLog₂ hTr₁ hTr₂ hMem₁ hMem₂
  let Bad n : Set (J[l n]→G[k]) := {x | ∃ i,ε≤ginibreAngularStepEnergy (x i)}
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  have hBad : Tendsto (fun n ↦ (ν n).real (Bad n)) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverCompactBridge_exit_zero k hT hε l t ht ht₀ hTime hl
  refine hC.congr_off Bad hBad (.of_forall fun n x hx ↦ ?_)
  have hSmall (i : J[l n]) : ginibreAngularStepEnergy (x i)<ε :=
    lt_of_not_ge fun hi ↦ hx ⟨i,hi⟩
  rw [(hEq n x hSmall).1,(hEq n x hSmall).2]

end NHBandPoisson
