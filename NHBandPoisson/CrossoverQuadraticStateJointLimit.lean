module

public import NHBandPoisson.CrossoverQuadraticStateExtend
public import NHBandPoisson.CrossoverContinuousShearConditionedLimit
public import NHBandPoisson.CrossoverShearReferenceCovariance

/-! The joint limit of the enlarged state retains the determinant return
weight as well as the preceding path and the independent log diagonal. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => X[k]×C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "H[" k "]" => I[k]→C(unitInterval,ℝ)
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])
local notation "S[" k "]" => Z[k]×(V[k]×ℝ)

def crossoverQuadraticStateWithReturn (k : ℕ) (x : S[k]) : X[k+1]×ℝ :=
  (crossoverQuadraticStateExtend k (x.1,x.2.1),x.2.2)

theorem continuous_crossoverQuadraticStateWithReturn (k : ℕ) :
    Continuous (crossoverQuadraticStateWithReturn k) :=
  ((continuous_crossoverQuadraticStateExtend k).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    continuous_snd.snd

def crossoverQuadraticStateWithReturnGrid (k l : ℕ) (x : S[k]) : X[k+1]×ℝ :=
  let F := crossoverQuadraticStateWithReturn k x
  ((F.1.1,crossoverPathResample l F.1.2),F.2)

theorem tendsto_crossoverQuadraticStateWithReturnGrid
    (k : ℕ) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    {μ : ℕ→ProbabilityMeasure S[k]} {μ₀ : ProbabilityMeasure S[k]} (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    Tendsto (fun n ↦ (μ n).map (crossoverQuadraticStateWithReturnGrid k (l n))) atTop
      (𝓝 (μ₀.map (crossoverQuadraticStateWithReturn k))) := by
  let G := crossoverQuadraticStateWithReturn k
  have hG : Continuous G := continuous_crossoverQuadraticStateWithReturn k
  refine tendsto_probabilityMeasure_map_of_varying_readout hμ
    (fun n ↦ crossoverQuadraticStateWithReturnGrid k (l n)) (fun n ↦ ?_) G hG ?_
  · exact ((hG.fst.fst.prodMk ((continuous_crossoverPathResample (l n)).comp hG.fst.snd)).prodMk hG.snd).measurable
  · intro ψ hψ x x₀ hx
    have h := hG.continuousAt.tendsto.comp hx
    have hL₁ : Tendsto (fun n ↦ (G (x n)).1.1) atTop (𝓝 (G x₀).1.1) := continuous_fst.fst.continuousAt.tendsto.comp h
    have hL₂ : Tendsto (fun n ↦ (G (x n)).1.2) atTop (𝓝 (G x₀).1.2) := continuous_fst.snd.continuousAt.tendsto.comp h
    have hR : Tendsto (fun n ↦ (G (x n)).2) atTop (𝓝 (G x₀).2) := continuous_snd.continuousAt.tendsto.comp h
    exact (hL₁.prodMk_nhds (tendsto_crossoverPathResample_of_tendsto (l∘ψ) (hL.comp hψ) hL₂)).prodMk_nhds hR

set_option maxHeartbeats 7100000 in
theorem exists_tendsto_crossoverTriangularClosureStateJointLaw
    (k : ℕ) (hk : 0<k) (μ : ℕ→ProbabilityMeasure Z[k]) {μ₀ : ProbabilityMeasure Z[k]}
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let w := crossoverTriangularShearWeight k
    let t := 3*(τ/2)/(2*(1-q₀))
    let β := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let C (n : ℕ) (x : Z[k]) := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u)))
    let A (n : ℕ) := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
    let T (n : ℕ) (p : Z[k]×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
    let F (A : R[k]) (C : C(unitInterval,R[k])) (f : V[k]) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C) f,
        crossoverGaussianReturnDensityRatio A (C 1))
    ∃ (G : Z[k]×H[k]→Z[k]×V[k]) (P₀ : Z[k]→ProbabilityMeasure V[k]), Measurable G ∧ Continuous P₀ ∧
      let C₀ (x : Z[k]) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
      (∀ n,Measurable (C n)) ∧ Continuous C₀ ∧ (∀ x,((C₀ x) 1).PosDef) ∧
      Tendsto (fun n ↦ ((((μ n).prod (ν n)).map (T n)).map (fun x ↦ (x.1,F (A n) (C n x.1) x.2))).map
        (crossoverQuadraticStateWithReturnGrid k (l n))) atTop
      (𝓝 (((((μ₀.prod β).map G).map (fun x ↦ (x.1,F (t • 1) (C₀ x.1) x.2)))).map
        (crossoverQuadraticStateWithReturn k))) := by
  intro w t β ν C A T F
  have hTri (x : Z[k]) (u : unitInterval) : (w (x,u)).IsLowerTriangular :=
    (crossoverTriangularShearWeight_lower_and_diag k (x,u)).1
  have hPos (x : Z[k]) (u : unitInterval) (i : Fin k) : 0<(w (x,u) i i).re := by
    rw [show w (x,u) i i=_ from (crossoverTriangularShearWeight_lower_and_diag k (x,u)).2 i,Complex.ofReal_re]
    exact Real.exp_pos _
  have hA : Tendsto A atTop (𝓝 (t • (1:R[k]))) :=
    tendsto_crossoverCyclicShearReferenceCovariance k l q W hq₀' hQL hRatio
  obtain ⟨G,P₀,hG,hP₀,_,hC,hC₀,hEnd,h⟩ :=
    exists_tendsto_crossoverCyclicComplexContinuousShearConditionedLaw_with_covariance
      k hk μ hμ w (continuous_crossoverTriangularShearWeight k) hTri hPos
      q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio A hA
  exact ⟨G,P₀,hG,hP₀,hC,hC₀,hEnd,tendsto_crossoverQuadraticStateWithReturnGrid k l hL h⟩

end NHBandPoisson
