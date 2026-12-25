module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicGrid
public import NHBandPoisson.CrossoverCompactBridgePrefixIntegral
public import NHBandPoisson.CompactCharacteristicReweight

/-! The cubic computed on a proper prefix remains asymptotically
independent of fixed grid observations on that prefix after the exact
compact heat bridge change of measure. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P" => Set.Ioi (0:ℝ)

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_integral_crossoverCompactBridgePrefixCubicGrid_sub_zero
    (k : ℕ) (hk : 0<k) {r : ℕ} {δ q₀ τ T₀ R₀ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hTot₀ : 0<T₀) (hRem₀ : 0<R₀)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (m l : ℕ→ℕ) (hm : Tendsto m atTop atTop) (hmL : ∀ n,m n≤l n)
    (hTot : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)*t n) atTop (𝓝 T₀))
    (hRem : Tendsto (fun n ↦ ((l n+1-m n:ℕ):ℝ)*t n) atTop (𝓝 R₀))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (m n:ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let μ n := Measure.pi (fun _ : Fin (m n) ↦
      (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n)))
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let pre (n : ℕ) (x : Fin (l n+1)→G[k]) (i : Fin (m n)) := x (Fin.castLE ((hmL n).trans (Nat.le_succ _)) i)
    ∃ (ζ : G[k]→M[k]) (ε : ℝ),
      0<ε ∧ ε≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,ginibreMatrixOperatorNorm (ζ u)≤s) ∧
      ∀ (ξ : ℝ) (g : C(Fin (r+1)→G[k],ℂ)),
        let U n (x : Fin (m n)→G[k]) := crossoverCompactFreeHeatGrid v x
        let F n (x : Fin (m n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
        let c n (x : Fin (m n)→G[k]) := Complex.exp (Complex.I*(↑(ξ*F n x):ℂ))
        Tendsto (fun n ↦ (∫ x,c n (pre n x) ∂ν n)-(∫ x,c n x ∂μ n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (∫ x,c n (pre n x)*g (U n (pre n x)) ∂ν n)-
          (∫ x,c n (pre n x) ∂ν n)*(∫ x,g (U n (pre n x)) ∂ν n)) atTop (𝓝 0) := by
  intro μ ν pre
  obtain ⟨ζ,ε,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBound,hCov⟩ :=
    exists_tendsto_integral_crossoverCompactFreeHeatCubicGrid_sub_zero k hk hδ hδ' h₀ h₀'
      q hq hBulk v hv hv₀ hv₁ t ht ht₀ m hm W hW hScale hRatio δLog s hLog hs
  refine ⟨ζ,ε,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBound,?_⟩
  intro ξ g U F c
  let ν' n := (ν n).map (pre n)
  let hpre (n : ℕ) : Measurable (pre n) := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let hν (n : ℕ) : IsProbabilityMeasure (ν n) := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let : ∀ n,IsProbabilityMeasure (ν' n) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hpre n).aemeasurable).mpr (hν n)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ by
    let := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
    infer_instance
  let R n : P := ⟨((l n+1-m n:ℕ):ℝ)*t n,
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hmL n)))) (ht n)⟩
  let T n : P := ⟨((l n+1:ℕ):ℝ)*t n,mul_pos (by positivity) (ht n)⟩
  let e : C(Fin (r+1)→G[k],G[k]) :=
    ⟨fun u ↦ u (Fin.last r),continuous_apply (Fin.last r)⟩
  let w (n : ℕ) : C(Fin (r+1)→G[k],ℂ) := (crossoverCompactBridgeReturnTest k (R n) (T n)).comp e
  let w₀ : C(Fin (r+1)→G[k],ℂ) := (crossoverCompactBridgeReturnTest k ⟨R₀,hRem₀⟩ ⟨T₀,hTot₀⟩).comp e
  let Rlim : P := ⟨R₀,hRem₀⟩
  let Tlim : P := ⟨T₀,hTot₀⟩
  have hR : Tendsto R atTop (𝓝 Rlim) := tendsto_subtype_rng.mpr hRem
  have hT : Tendsto T atTop (𝓝 Tlim) := tendsto_subtype_rng.mpr hTot
  have hRT : Tendsto (fun n ↦ (R n,T n)) atTop (𝓝 (Rlim,Tlim)) := hR.prodMk_nhds hT
  let returnTest (p : P×P) : C(Fin (r+1)→G[k],ℂ) := (crossoverCompactBridgeReturnTest k p.1 p.2).comp e
  have hPrecomp : Continuous (fun f : C(G[k],ℂ) ↦ f.comp e) := ContinuousMap.continuous_precomp (Z:=ℂ) e
  have hcW : Continuous returnTest := hPrecomp.comp (continuous_crossoverCompactBridgeReturnTest k)
  have hw : Tendsto w atTop (𝓝 w₀) := by
    change Tendsto (returnTest ∘ (fun n ↦ (R n,T n))) atTop (𝓝 (returnTest (Rlim,Tlim)))
    exact (hcW.tendsto (Rlim,Tlim)).comp hRT
  have hEnd (n : ℕ) (x : Fin (m n)→G[k]) : e (U n x)=ginibreOrderedFinProduct x := by
    change ginibreGroupIntervalProduct x 0 (crossoverBlockGridIndex (m n) 1 (v (Fin.last r))*1)=_
    rw [hv₁,crossoverBlockGridIndex_one,Nat.div_one,Nat.mul_one,ginibreGroupIntervalProduct_prefix x le_rfl]
    rfl
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverCompactFreeHeatGrid v
  have hF (n : ℕ) : Measurable (F n) := (measurable_crossoverCompactLinearCubicPhase _ _).comp
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i))
  have hc (n : ℕ) : Measurable (c n) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hF n).const_mul ξ)))
  have hc₁ (n : ℕ) (x : Fin (m n)→G[k]) : ‖c n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  have hRead (n : ℕ) (f : (Fin (m n)→G[k])→ℂ) (hf : Measurable f) :
      (∫ x,f x ∂ν' n)=∫ x,w n (U n x)*f x ∂μ n := by
    have h := integral_crossoverCompactBridge_prefix_eq_of_le k (m n) (l n) (hmL n) (ht n) f hf
    have he : (∫ x,f x ∂ν' n)=∫ x,f (pre n x) ∂ν n :=
      integral_map (hpre n).aemeasurable hf.aestronglyMeasurable
    rw [he]
    simp only [w,ContinuousMap.comp_apply,hEnd]
    exact h
  have H := tendsto_compactCharacteristicCovariance_of_continuous_reweight μ ν' U c hU hc hc₁
    w w₀ hw hRead (hCov ξ) g
  have hMap (n : ℕ) (f : (Fin (m n)→G[k])→ℂ) (hf : Measurable f) :
      (∫ x,f x ∂ν' n)=∫ x,f (pre n x) ∂ν n :=
    integral_map (hpre n).aemeasurable hf.aestronglyMeasurable
  refine ⟨H.1.congr (fun n ↦ by rw [hMap n _ (hc n)]),H.2.congr (fun n ↦ ?_)⟩
  have hPres : MeasurePreserving (pre n) (ν n) (ν' n) := ⟨hpre n,rfl⟩
  rw [compactCharacteristicCovarianceCLM_apply]
  exact (compact_covariance_pullback hPres (hU n) (hc n) g).symm

end NHBandPoisson
