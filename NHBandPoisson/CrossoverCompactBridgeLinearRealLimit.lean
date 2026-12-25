module

public import NHBandPoisson.CrossoverBridgeConvergenceInProbability
public import NHBandPoisson.CrossoverCompactChartActionApproximation
public import NHBandPoisson.CrossoverCompactBridgeOrdinaryQuartic
public import NHBandPoisson.CrossoverCompactBridgeCommutatorLimit
public import NHBandPoisson.CrossoverCompactBridgeDetQuadraticLimit

/-! Three stationary Gaussian means give the compact action's real
correction on one common heat-logarithm chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

def crossoverCompactLinearActionRealLimit (k : ℕ) (T S q : ℝ) : ℝ :=
  let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  let d := -a/b
  let r := Real.sqrt ((b⁻¹)^2/(1-d^2))
  let f (x : V[k]×V[k]) := (r • x.2,b⁻¹ • x.1+(d*r) • x.2)
  (T*S)*(∫ x,crossoverCompactStandardizedQuartic q (f x) ∂γ.prod γ)-
    ((1-q)/36)*((a*b)^2*((T*S)*(∫ x,crossoverCompactStandardizedCommutator (f x) ∂γ.prod γ)))-
    (k:ℝ)*(T*(∫ x,crossoverCompactStandardizedDetQuadratic (f x) ∂γ.prod γ))

set_option maxHeartbeats 10500000 in
theorem tendsto_crossoverCompactBridge_linearActionRealCorrection
    (k : ℕ) (hk : 0<k) {T S qMax q₀ : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax)
    (ζ : G[k]→M[k]) {ε : ℝ} (hε : 0<ε)
    (hζ : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val) :
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let R n (x : Fin (l n+1)→G[k]) :=
      let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      let Y := ginibreCyclicLinearFilterInverse p a (1-a) (l n+1) (ζ ∘ x)
      crossoverCompactLinearActionRealCorrection p (W n) (q n) Y
    CrossoverTendstoInProbability ν R (crossoverCompactLinearActionRealLimit k T S q₀) := by
  intro ν R
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let p n := (finRotate (l n+1)).symm
  let a n := ginibreAngularIncrementWeight (q n)
  let Y n (z : Fin (l n+1)→M[k]) := ginibreCyclicLinearFilterInverse (p n) (a n) (1-a n) (l n+1) z
  let U n (z : Fin (l n+1)→M[k]) (_ : Fin (l n+1)→G[k]) :=
    W n*∑ i,(crossoverCompactAngularLogQuartic (q n) (Y n z (p n i)) (Y n z i)).re
  let V n (z : Fin (l n+1)→M[k]) (_ : Fin (l n+1)→G[k]) :=
    W n*∑ i,crossoverCompactFilterCommutatorSq (q n) (Y n z (p n i)) (Y n z i)
  let D n (z : Fin (l n+1)→M[k]) (_ : Fin (l n+1)→G[k]) :=
    crossoverCompactLogDetQuadratic (p n) (Y n z)
  obtain ⟨εU,ζU,hεU,_,_,_,_,hLogU,_,_,_,hU⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_ordinaryQuartic k hk zero_lt_one zero_lt_one
      hT hqMax₀ hqMax₁ l t W q ht ht₀ hTime hl hWidth hq hRange hq₀
  obtain ⟨εV,ζV,hεV,_,_,_,_,hLogV,_,_,_,hV⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_commutatorQuartic k hk zero_lt_one zero_lt_one
      hT hqMax₁ l t W q ht ht₀ hTime hl hWidth hq hRange hq₀
  obtain ⟨εD,ζD,hεD,_,_,_,_,hLogD,_,_,_,hD⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_detQuadratic k hk zero_lt_one zero_lt_one
      hT hqMax₁ l t q ht ht₀ hTime hl hq hRange hq₀
  have hU' := CrossoverTendstoInProbability.compactLog_congr k hT l t ht ht₀ hTime hl
    hεU hε ζU ζ (fun u hu ↦ (hLogU u hu).1) hζ U hU
  have hV' := CrossoverTendstoInProbability.compactLog_congr k hT l t ht ht₀ hTime hl
    hεV hε ζV ζ (fun u hu ↦ (hLogV u hu).1) hζ V hV
  have hD' := CrossoverTendstoInProbability.compactLog_congr k hT l t ht ht₀ hTime hl
    hεD hε ζD ζ (fun u hu ↦ (hLogD u hu).1) hζ D hD
  have hv := hV'.mul_tendsto (fun n ↦ (1-q n)/36) ((hq.const_sub 1).div_const 36)
  have hd := hD'.mul_tendsto (fun _ ↦ (k:ℝ)) tendsto_const_nhds
  have h := (hU'.sub hv).sub hd
  refine h.congr fun n x ↦ ?_
  dsimp only [U,V,D,R,Y,p,a,crossoverCompactLinearActionRealCorrection]
  ring

end NHBandPoisson
