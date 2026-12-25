module

public import NHBandPoisson.CrossoverCompactBridgeCubicLimit
public import NHBandPoisson.CrossoverCompactBridgeGridEndpoint
public import NHBandPoisson.CrossoverCompactBridgeMarkedGrid
public import NHBandPoisson.CrossoverCompactBridgePathLimit
public import NHBandPoisson.CrossoverPathResampling
public import NHBandPoisson.MarkedDyadicPathWeakLimit

/-! The full compact cyclic cubic and the interpolated compact heat
bridge have a joint weak limit with independent components. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

set_option maxHeartbeats 10500000 in
theorem exists_tendsto_crossoverCompactBridgeCubicJointPath_with_variance
    (k : ℕ) (hk : 0<k) {δ q₀ τ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let L n := 1+l n+1
    let μ n : ProbabilityMeasure (Fin (L n)→G[k]) :=
      ⟨ginibreSpectralHeatBridge k (t n) (1+l n),isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _⟩
    let T := τ/(2*(1-q₀)/3)
    let hT : 0<T := div_pos hτ (by linarith only [hδ,h₀'])
    ∃ (ζ : G[k]→M[k]) (ε : ℝ) (σ : NNReal) (B : ProbabilityMeasure Path[k]),
      0<ε ∧ ε≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,ginibreMatrixOperatorNorm (ζ u)≤s) ∧
      (q₀=0 → (σ:ℝ)=crossoverCompactCriticalCubicVariance k) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      Tendsto (fun n ↦ (μ n).map (fun x ↦
        (crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x),
          crossoverCompactBridgeInterpolatedPath (1+l n) x)))
        atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod B)) := by
  intro L μ T hT
  let b (n : ℕ) := 1+l n
  have hTime : Tendsto (fun n ↦ (b n+1:ℝ)*t n) atTop (𝓝 T) := by
    have h := tendsto_crossoverCompactCriticalHeatTime hδ h₀' q hq (hBulk.mono fun _ h ↦ h.2)
      t L W hW hScale hRatio
    simpa only [L,b,Nat.cast_add,Nat.cast_one] using h
  obtain ⟨ζ,ε,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hSize,hCov⟩ :=
    exists_tendsto_integral_crossoverCompactBridgeCubicGrid_sub_zero k hk hδ hδ' h₀ h₀' hτ
      q hq hBulk l hl t ht ht₀ W hW hScale hRatio δLog s hLog hs
  obtain ⟨σ,hVariance,hScalar⟩ := exists_tendsto_crossoverCompactBridgeLinearCubic_with_variance k hk hδ hδ' h₀ h₀' hτ
    q hq hBulk l hl t ht ht₀ W hW hScale hRatio ζ hζ hε (fun u h ↦ (hExp u h).1)
  obtain ⟨B,hB,hPath⟩ := exists_crossoverCompactBridgePathLimit k hk hT
  refine ⟨ζ,ε,σ,B,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hSize,hVariance,hB,?_⟩
  let A := (zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)
  let a (n : ℕ) (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
  let p n := crossoverCompactBridgeInterpolatedPath (k:=k) (b n)
  let P n := (μ n).map (fun x ↦ (a n x,p n x))
  have ha (n : ℕ) : Measurable (a n) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp
      (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i))
  have hp (n : ℕ) : Measurable (p n) := measurable_crossoverCompactBridgeInterpolatedPath _
  have hpLim : Tendsto (fun n ↦ (μ n).map (p n)) atTop (𝓝 B) :=
    hPath b t ht ht₀ hTime
  let v (d : ℕ) := crossoverGridEndpoint d
  let J (d : ℕ) (f : Path[k]) (i : Fin (d+2)) := f (v d i)
  let I (d : ℕ) := crossoverLatticeInterpolatedPath (E:=E[k]) d
  have hJ (d : ℕ) : Continuous (J d) := continuous_crossoverCompactPathEval (v d)
  have hI (d : ℕ) : Continuous (I d) := continuous_crossoverLatticeInterpolatedPath d
  have hClose (f : Path[k]) : Tendsto (fun d ↦ I d (J d f)) atTop (𝓝 f) :=
    tendsto_crossoverPathResample_fixed id tendsto_id f
  change Tendsto P atTop (𝓝 (A.prod B))
  refine tendsto_markedPathLaw_of_marginals_and_readouts P (A.prod B) J I hJ hI hClose ?_ ?_ ?_
  · rw [ProbabilityMeasure.map_fst_prod]
    refine hScalar.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    exact (Measure.map_map measurable_fst ((ha n).prodMk (hp n))).symm
  · rw [ProbabilityMeasure.map_snd_prod]
    refine hpLim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    exact (Measure.map_map measurable_snd ((ha n).prodMk (hp n))).symm
  · intro d
    have hv₁ : v d (Fin.last (d+1))=1 := by
      apply Subtype.ext
      change ((d+1:ℕ):ℝ)/(d+1:ℝ)=1
      rw [Nat.cast_succ,div_self (by positivity)]
    let w : Fin (d+1)→unitInterval := v d ∘ Fin.castSucc
    have hw : Monotone w := by
      intro i j hij
      change (i.val:ℝ)/(d+1:ℝ)≤(j.val:ℝ)/(d+1:ℝ)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
    have hw₀ : w 0=0 := by
      apply Subtype.ext
      simp [w,v,crossoverGridEndpoint]
    have hw₁ : (w (Fin.last d):ℝ)<1 := by
      change (d:ℝ)/(d+1:ℝ)<1
      exact (div_lt_one (by positivity)).mpr (lt_add_one _)
    have hOn (ξ : ℝ) (g : C(Fin (d+2)→G[k],ℂ)) :
        let U n (x : Fin (L n)→G[k]) := crossoverCompactFreeHeatGrid (v d) x
        let c n (x : Fin (L n)→G[k]) := compactPhaseCharacter ξ (a n x)
        Tendsto (fun n ↦ (∫ x,c n x*g (U n x) ∂(μ n:Measure _))-
          (∫ x,c n x ∂(μ n:Measure _))*(∫ x,g (U n x) ∂(μ n:Measure _))) atTop (𝓝 0) := by
      intro U c
      let g' : C(Fin (d+1)→G[k],ℂ) :=
        g.comp ⟨crossoverAppendPinnedEndpoint,continuous_crossoverAppendPinnedEndpoint d⟩
      exact tendsto_crossoverCompactBridgeCubicGrid_add_endpoint b t (v d) hv₁ c g
        (hCov w hw hw₀ hw₁ ξ g')
    have hGrid := tendsto_crossoverCompactBridge_markedGrid_of_charCovariance k (v d) b t ht ht₀ hT hTime
      (Eventually.of_forall fun n ↦ Nat.le_add_right _ _) a ha A B hScalar hpLim hOn
    have hId : A.map id=A := ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [← ProbabilityMeasure.map_prod_map A B measurable_id (hJ d).measurable,hId]
    refine hGrid.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    exact (Measure.map_map (measurable_id.prodMap (hJ d).measurable) ((ha n).prodMk (hp n))).symm

theorem exists_tendsto_crossoverCompactBridgeCubicJointPath
    (k : ℕ) (hk : 0<k) {δ q₀ τ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let L n := 1+l n+1
    let μ n : ProbabilityMeasure (Fin (L n)→G[k]) :=
      ⟨ginibreSpectralHeatBridge k (t n) (1+l n),isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _⟩
    let T := τ/(2*(1-q₀)/3)
    let hT : 0<T := div_pos hτ (by linarith only [hδ,h₀'])
    ∃ (ζ : G[k]→M[k]) (ε : ℝ) (σ : NNReal) (B : ProbabilityMeasure Path[k]),
      0<ε ∧ ε≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,ginibreMatrixOperatorNorm (ζ u)≤s) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      Tendsto (fun n ↦ (μ n).map (fun x ↦
        (crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x),
          crossoverCompactBridgeInterpolatedPath (1+l n) x)))
        atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod B)) := by
  intro L μ T hT
  obtain ⟨ζ,ε,σ,B,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hSize,_,hB,h⟩ :=
    exists_tendsto_crossoverCompactBridgeCubicJointPath_with_variance
      k hk hδ hδ' h₀ h₀' hτ q hq hBulk l hl t ht ht₀ W hW hScale hRatio δLog s hLog hs
  exact ⟨ζ,ε,σ,B,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hSize,hB,h⟩

end NHBandPoisson
