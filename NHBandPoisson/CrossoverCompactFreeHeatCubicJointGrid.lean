module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicGrid
public import NHBandPoisson.CrossoverCompactFreeHeatCubicJointEndpoint
public import NHBandPoisson.CrossoverCompactFreeHeatGridLaw

/-! At a positive critical ratio the genuine compact heat walk on a
fixed finite grid and its scaled cyclic cubic converge to a product law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

set_option maxHeartbeats 18500000 in
theorem exists_tendsto_crossoverCompactFreeHeatCubicJointGrid (k : ℕ) (hk : 0<k) {r : ℕ}
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n : ProbabilityMeasure (Fin (L n)→G[k]) :=
      ⟨Measure.pi (fun _ ↦ η n),by
        let := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
        infer_instance⟩
    let T := τ/(2*(1-q₀)/3)
    let B := crossoverCompactFreeHeatGridLimit k v T
    ∃ (ζ : G[k] → M[k]) (εLog : ℝ) (σ : ℝ≥0),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      Tendsto (fun n ↦ (ν n).map (fun x ↦
        (crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x),crossoverCompactFreeHeatGrid v x))) atTop
        (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod B)) := by
  intro η ν T B
  obtain ⟨ζ,ε,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBound,hCov⟩ :=
    exists_tendsto_integral_crossoverCompactFreeHeatCubicGrid_sub_zero
      k hk hδ hδ' h₀ h₀' q hq hBulk v hv hv₀ hv₁ t ht hT L hL W hW hScale hRatio δLog s hLog hs
  have hTime : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T) :=
    tendsto_crossoverCompactCriticalHeatTime hδ h₀' q hq (hBulk.mono fun _ h ↦ h.2) t L W hW hScale hRatio
  have hT₁ : 0<T := div_pos hτ (by linarith only [hδ,h₀'])
  have hU : Tendsto (fun n ↦ (ν n).map (crossoverCompactFreeHeatGrid v)) atTop (𝓝 B) :=
    tendsto_probabilityMeasure_crossoverCompactFreeHeatGrid k v hv hv₀ hv₁ hT₁ t ht L hL hTime
  let E := EuclideanSpace ℂ (Fin (r+1)×(Fin k×Fin k))
  let e (u : Fin (r+1)→G[k]) : E := WithLp.toLp 2 (fun p ↦ (u p.1).val p.2.1 p.2.2)
  have hVal (i : Fin (r+1)) : Continuous (fun u : Fin (r+1)→G[k] ↦ (u i).val) :=
    continuous_subtype_val.comp (continuous_apply i)
  have he : Continuous e := (PiLp.continuous_toLp 2 (fun _ : Fin (r+1)×(Fin k×Fin k) ↦ ℂ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2.2).comp
      ((continuous_apply p.2.1).comp (hVal p.1)))
  have hinj : Function.Injective e := by
    intro u w h
    funext i
    apply Subtype.ext
    ext a b
    exact congrArg (fun z : E ↦ z.ofLp (i,a,b)) h
  obtain ⟨σ,h⟩ := exists_tendsto_crossoverCompactFreeHeatCubicJointReadout e (he.isClosedEmbedding hinj) k hk
    hδ hδ' h₀ h₀' q hq hBulk t ht hT L hL W hW hScale hRatio δLog s hLog hs
    ζ ε hε hζ (fun u hu ↦ (hExp u hu).1) (fun _ ↦ crossoverCompactFreeHeatGrid v)
    (fun _ ↦ measurable_crossoverCompactFreeHeatGrid v) B hU hCov
  exact ⟨ζ,ε,σ,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBound,h⟩

end NHBandPoisson
