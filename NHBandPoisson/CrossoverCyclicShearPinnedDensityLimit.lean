module

public import NHBandPoisson.CrossoverShearJointReadoutLaw
public import NHBandPoisson.CrossoverBrownianShearReturnWeight
public import NHBandPoisson.CrossoverContinuousShearConditionedLimit
public import NHBandPoisson.CrossoverShearReferenceCovariance

/-! The actual conditioned lattice shear converges jointly with its
return factor. The limiting rank step uses the pinned Brownian
fiber and the Gaussian value density at zero. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])
local notation "S[" k "]" => C(unitInterval,R[k])

set_option maxHeartbeats 16000000 in
theorem exists_tendsto_crossoverCyclicShearPinnedDensityLaw
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (hk : 0<k) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (hTri : ∀ x u,(w (x,u)).IsLowerTriangular) (hPos : ∀ x u i,0<(w (x,u) i i).re)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let B := t • (1:R[k])
    let A (x : X) := t • crossoverBrownianShearIntegratedGram k (fun u ↦ w (x,u))
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let C (n : ℕ) (x : X) := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u)))
    let F (n : ℕ) (p : X×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
    let J (E : R[k]) (H : X→S[k]) (p : X×V[k]) := (p.1,
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (H p.1)) p.2,
        crossoverGaussianReturnDensityRatio E (H p.1 1)))
    ∃ (P : X→ProbabilityMeasure V[k]) (Q : ProbabilityMeasure (X×(V[k]×ℝ))),
      Continuous P ∧
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u)))
        atTop (𝓝 (P x))) ∧
      Tendsto (fun n ↦ (((μ n).prod (ν n)).map (F n)).map
        (J (crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)) (C n))) atTop (𝓝 Q) ∧
      ∀ (φ : X×V[k]→ℝ≥0∞),Measurable φ →
        (∫⁻ x,ENNReal.ofReal x.2.2*φ (x.1,x.2.1) ∂(Q:Measure (X×(V[k]×ℝ)))) =
          ∫⁻ x,ENNReal.ofReal (crossoverShearEndpointDensity (A x) 0/crossoverShearEndpointDensity B 0)*
            (∫⁻ f,φ (x,f) ∂(crossoverPathTerminalBridgeLaw (P x) 0:Measure V[k])) ∂(μ₀:Measure X) := by
  intro t B A ν C F J
  obtain ⟨P,hP,hMesh,hC,hC₀,hDef,hSeq⟩ :=
    exists_crossoverCyclicComplexShear_fiber_covariance k hk w hw hTri hPos
      q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P x)
  obtain ⟨G,hG,hFib,hWeak⟩ := exists_tendsto_crossoverCyclicComplexContinuousShearLaw_with_fibers
    k μ hμ w hw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio P hMesh
  let D := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
  obtain ⟨hMap,hFib₀⟩ := crossoverJointReadoutLaw_eq_base_and_fiber μ₀ D G hG P hFib
  let g := Prod.snd ∘ G
  have hg : Measurable g := measurable_snd.comp hG
  let U := ((μ₀.prod D).map (fun p ↦ (p.1,g p)))
  have hWeak' : Tendsto (fun n ↦ ((μ n).prod (ν n)).map (F n)) atTop (𝓝 U) := by
    change Tendsto (fun n ↦ ((μ n).prod (ν n)).map (F n)) atTop (𝓝 ((μ₀.prod D).map G)) at hWeak
    rwa [hMap] at hWeak
  let E (n : ℕ) := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
  have hE : Tendsto E atTop (𝓝 B) :=
    tendsto_crossoverCyclicShearReferenceCovariance k l q W hq₀' hQL hRatio
  let Q := U.map (J B C₀)
  have hUnit (x : X) : IsUnit ((C₀ x) 1).det := (Matrix.isUnit_iff_isUnit_det _).mp (hDef x).isUnit
  have hLim : Tendsto (fun n ↦ (((μ n).prod (ν n)).map (F n)).map (J (E n) (C n))) atTop (𝓝 Q) :=
    tendsto_crossoverJointShearConditioning _ hWeak' C C₀ hC hC₀ hSeq hUnit E hE
  refine ⟨P,Q,hP,hMesh,hLim,?_⟩
  intro φ hφ
  have ht : 0<t := by unfold t; positivity
  let K (p : X×V[k]) := (p.1,
    crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C₀ p.1)) p.2)
  have hReg : Measurable (fun p : X×V[k] ↦ (K p).2) :=
    continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
      ((measurable_crossoverMatrixTerminalCoefficient.comp (hC₀.measurable.comp measurable_fst)).prodMk measurable_snd)
  have hReturn : Measurable (fun p : X×V[k] ↦ (J B C₀ p).2.2) := by
    have he : Continuous (fun x : S[k] ↦ (x 1).det) := (continuous_eval_const (1:unitInterval)).matrix_det
    exact Real.continuous_sqrt.measurable.comp
      (measurable_const.div (he.measurable.comp (hC₀.measurable.comp measurable_fst)))
  have hJ : Measurable (J B C₀) := measurable_fst.prodMk (hReg.prodMk hReturn)
  have hK : Measurable K := measurable_fst.prodMk hReg
  have hTest : Measurable (fun p : X×(V[k]×ℝ) ↦ ENNReal.ofReal p.2.2*φ (p.1,p.2.1)) :=
    measurable_snd.snd.ennreal_ofReal.mul
      (hφ.comp (measurable_fst.prodMk measurable_snd.fst))
  have hTest' : Measurable (fun p : X×V[k] ↦
      ENNReal.ofReal (crossoverGaussianReturnDensityRatio B (C₀ p.1 1))*φ p) := by
    have he : Continuous (fun x : S[k] ↦ (x 1).det) := (continuous_eval_const (1:unitInterval)).matrix_det
    exact ((Real.continuous_sqrt.measurable.comp
      (measurable_const.div (he.measurable.comp (hC₀.measurable.comp measurable_fst)))).ennreal_ofReal).mul hφ
  have hInt := lintegral_crossoverBrownianShearReturnProjection k ht μ₀ D w
    (fun x ↦ hw.comp (continuous_const.prodMk continuous_id)) g hg P hFib₀ hMesh hC₀.measurable φ hφ
  change (∫⁻ (p : X×V[k]),ENNReal.ofReal (crossoverGaussianReturnDensityRatio B (C₀ p.1 1))*φ p
    ∂((U.map K):Measure (X×V[k])))=_ at hInt
  rw [ProbabilityMeasure.toMeasure_map,lintegral_map hTest' hK] at hInt
  unfold Q
  rw [ProbabilityMeasure.toMeasure_map,lintegral_map hTest hJ]
  exact hInt

end NHBandPoisson
