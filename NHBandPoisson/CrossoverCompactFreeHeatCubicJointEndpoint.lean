module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicEndpoint
public import NHBandPoisson.CrossoverCompactFreeHeatEndpointLaw
public import NHBandPoisson.CrossoverCompactHeatCubicCutoffInvariant
public import NHBandPoisson.MarkedCompactCharacteristicProduct
public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath

/-! At a positive critical ratio the genuine compact heat endpoint
and its scaled linear-filter cubic converge jointly to a product law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

theorem tendsto_crossoverCompactCriticalHeatTime
    {δ q₀ τ : ℝ} (hδ : 0<δ) (h₀ : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,q n≤1-δ)
    (t : ℕ→ℝ) (L : ℕ→ℕ) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 (τ/(2*(1-q₀)/3))) := by
  let c n := 2*(1-q n)/3
  let c₀ := 2*(1-q₀)/3
  have hc₀ : 0<c₀ := by unfold c₀; linarith
  have hc : Tendsto c atTop (𝓝 c₀) := ((tendsto_const_nhds.sub hq).const_mul 2).div_const 3
  have hInv : Tendsto (fun n ↦ W n*t n) atTop (𝓝 c₀⁻¹) := by
    refine (hc.inv₀ hc₀.ne').congr' ?_
    filter_upwards [hScale,hBulk] with n hn hqn
    have h : 0<c n := by unfold c; linarith only [hδ,hqn]
    apply mul_left_cancel₀ h.ne'
    rw [mul_inv_cancel₀ h.ne']
    calc
      _ = W n*(2*(1-q n)/3)*t n := hn.symm
      _ = _ := by dsimp only [c]; ring
  have h := hRatio.mul hInv
  rw [← div_eq_mul_inv] at h
  refine h.congr fun n ↦ ?_
  calc
    _ = ((L n:ℝ)/W n)*W n*t n := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (hW n).ne']

set_option maxHeartbeats 18500000 in
theorem exists_tendsto_crossoverCompactFreeHeatCubicJointReadout
    {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E]
    (e : Y→E) (he : IsClosedEmbedding e) (k : ℕ) (hk : 0<k)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s)
    (ζ : G[k]→M[k]) (ε : ℝ) (hε : 0<ε) (hζ : Measurable ζ)
    (hExp : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val)
    (u : ∀ n,(Fin (L n)→G[k])→Y) (hu : ∀ n,Measurable (u n)) (B : ProbabilityMeasure Y) :
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n : ProbabilityMeasure (Fin (L n)→G[k]) :=
      ⟨Measure.pi (fun _ ↦ η n),by
        let := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
        infer_instance⟩
    Tendsto (fun n ↦ (ν n).map (u n)) atTop (𝓝 B) →
    (∀ (ξ : ℝ) (g : C(Y,ℂ)),
      let f n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
      let c n (x : Fin (L n)→G[k]) := Complex.exp (Complex.I*(↑(ξ*f n x):ℂ))
      Tendsto (fun n ↦ (∫ x,c n x*g (u n x) ∂(ν n:Measure _))-
        (∫ x,c n x ∂(ν n:Measure _))*(∫ x,g (u n x) ∂(ν n:Measure _))) atTop (𝓝 0)) →
    ∃ σ : ℝ≥0, Tendsto (fun n ↦ (ν n).map (fun x ↦
      (crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x),u n x))) atTop
        (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod B)) := by
  intro η ν hU hCov
  obtain ⟨ζ',ε',σ,hε',_,hζ',_,_,hExp',_,_,hScalar⟩ :=
    exists_tendsto_crossoverCompactFreeHeatLinearCubic
      k hk hδ hδ' h₀ h₀' q hq hBulk t ht hT L hL W hW hScale hRatio δLog s hLog hs
  refine ⟨σ,?_⟩
  let A := (zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)
  let f n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
  let f' n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ' ∘ x)
  have hF (n : ℕ) : Measurable (f n) := (measurable_crossoverCompactLinearCubicPhase _ _).comp
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i))
  have hF' (n : ℕ) : Measurable (f' n) := (measurable_crossoverCompactLinearCubicPhase _ _).comp
    (measurable_pi_iff.mpr fun i ↦ hζ'.comp (measurable_pi_apply i))
  obtain ⟨D,hD,K,hK,hTot,_⟩ := exists_crossoverCompactCriticalStepBounds hδ q hBulk t ht L hL W hW hScale hRatio
  have hLogDiff := tendsto_measure_crossoverCompactFreeHeatLog_diff_zero k hk t ht hT L D hTot
    ζ ζ' hε hε' hExp (fun u h ↦ (hExp' u h).1)
  have hFDiff (a : ℝ) (ha : 0<a) :
      Tendsto (fun n ↦ (ν n:Measure _) {x | a<dist (f n x) (f' n x)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLogDiff
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
    intro x hx hEq
    change a<dist (f n x) (f' n x) at hx
    have he : f n x=f' n x := congrArg (crossoverCompactLinearCubicPhase (q n) (W n)) hEq
    simp only [he,dist_self] at hx
    exact (not_lt_of_ge ha.le) hx
  have hMark : Tendsto (fun n ↦ (ν n).map (f n)) atTop (𝓝 A) :=
    tendsto_probabilityMeasure_map_of_coupled_dist_zero ν f f' hF hF' hFDiff hScalar
  exact tendsto_probabilityMeasure_markedCompact_of_charCovariance e he ν f u hF hu A B hMark hU hCov

set_option maxHeartbeats 18500000 in
theorem exists_tendsto_crossoverCompactFreeHeatCubicJointEndpoint (k : ℕ) (hk : 0<k)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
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
    let B : ProbabilityMeasure (G[k]) := ⟨
      (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k T),
      isProbabilityMeasure_ginibreSpectralHeatStep k T (by
        exact div_pos hτ (by linarith only [hδ,h₀']))⟩
    ∃ (ζ : G[k] → M[k]) (εLog : ℝ) (σ : ℝ≥0),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      Tendsto (fun n ↦ (ν n).map (fun x ↦
        (crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x),ginibreOrderedFinProduct x))) atTop
        (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod B)) := by
  intro η ν T B
  obtain ⟨ζ,ε,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBound,hCov⟩ :=
    exists_tendsto_integral_crossoverCompactFreeHeatCubicEndpoint_sub_zero
      k hk hδ hδ' h₀ h₀' q hq hBulk t ht hT L hL W hW hScale hRatio δLog s hLog hs
  have hTime : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T) :=
    tendsto_crossoverCompactCriticalHeatTime hδ h₀' q hq (hBulk.mono fun _ h ↦ h.2) t L W hW hScale hRatio
  have hT₁ : 0<T := div_pos hτ (by linarith only [hδ,h₀'])
  have hU : Tendsto (fun n ↦ (ν n).map ginibreOrderedFinProduct) atTop (𝓝 B) :=
    tendsto_probabilityMeasure_crossoverCompactFreeHeatEndpoint k hT₁ t ht L (hL.eventually_ge_atTop 1) hTime
  have hInjective : Function.Injective (crossoverCompactUnitaryEmbedding (k:=k)) := by
    intro u v h
    apply Subtype.ext
    ext i j
    exact congrArg (fun z : EuclideanSpace ℂ (Fin k×Fin k) ↦ z.ofLp (i,j)) h
  have hE := (continuous_crossoverCompactUnitaryEmbedding k).isClosedEmbedding hInjective
  obtain ⟨σ,h⟩ := exists_tendsto_crossoverCompactFreeHeatCubicJointReadout _ hE k hk
    hδ hδ' h₀ h₀' q hq hBulk t ht hT L hL W hW hScale hRatio δLog s hLog hs
    ζ ε hε hζ (fun u hu ↦ (hExp u hu).1) (fun _ ↦ ginibreOrderedFinProduct)
    (fun _ ↦ measurable_ginibreOrderedFinProduct _) B hU hCov
  exact ⟨ζ,ε,σ,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBound,h⟩

end NHBandPoisson
