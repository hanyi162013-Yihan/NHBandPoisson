module

public import NHBandPoisson.CrossoverGaussianPathTerminalRegression
public import NHBandPoisson.CrossoverBrownianShearEndpointDensity

/-! The Brownian shear endpoint can be disintegrated by translating
a common pinned Gaussian residual. The formula also specifies the
conditional law at the zero endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "V" => C(unitInterval,E)
local notation "M" => C(unitInterval,Matrix I I ℝ)

set_option maxHeartbeats 6800000 in
theorem indepFun_crossoverPathTerminalRegression_of_weak
    {P : ℕ→ProbabilityMeasure V} {Q : ProbabilityMeasure V}
    (hWeak : Tendsto P atTop (𝓝 Q))
    (hCov : Tendsto (fun m ↦ crossoverMatrixRowEndpointCrossMoment (P m)) atTop
      (𝓝 (crossoverMatrixRowEndpointCrossMoment Q)))
    (hEnd : IsUnit (crossoverMatrixRowEndpointCrossMoment Q 1).det)
    (hG : ∀ m,IsGaussian (P m:Measure V))
    (hMean : ∀ m (j : I),(∫ f : V,(f 1) j ∂(P m:Measure V))=0) :
    IndepFun (crossoverMatrixTerminalRegressionPath
      (crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment Q)))
      (fun f : V ↦ f 1) (Q:Measure V) := by
  let C := crossoverMatrixRowEndpointCrossMoment Q
  let A m := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment (P m))
  let A₀ := crossoverMatrixTerminalCoefficient C
  let e (f : V) := f 1
  let R (a : M) := crossoverMatrixTerminalRegressionPath a
  let J (a : M) (f : V) := (R a f,e f)
  have he : Continuous e := continuous_eval_const (1:unitInterval)
  have hR : Continuous (fun p : M×V ↦ R p.1 p.2) :=
    continuous_crossoverMatrixTerminalRegressionPath
  have hJ : Continuous (fun p : M×V ↦ J p.1 p.2) := hR.prodMk (he.comp continuous_snd)
  have hJfixed (a : M) : Continuous (J a) := hJ.comp (continuous_const.prodMk continuous_id)
  have hRfixed (a : M) : Continuous (R a) := hR.comp (continuous_const.prodMk continuous_id)
  have hA : Tendsto A atTop (𝓝 A₀) :=
    (continuousAt_crossoverMatrixTerminalCoefficient _ hEnd).tendsto.comp hCov
  have hJL : Tendsto (fun m ↦ (P m).map (J (A m))) atTop (𝓝 (Q.map (J A₀))) := by
    apply tendsto_probabilityMeasure_map_of_varying_readout hWeak
      (fun m ↦ J (A m)) (fun m ↦ (hJfixed (A m)).measurable) (J A₀) (hJfixed A₀)
    intro ψ hψ f f₀ hf
    exact hJ.continuousAt.tendsto.comp ((hA.comp hψ).prodMk_nhds hf)
  have hRL : Tendsto (fun m ↦ (P m).map (R (A m))) atTop (𝓝 (Q.map (R A₀))) := by
    apply tendsto_probabilityMeasure_map_of_varying_readout hWeak
      (fun m ↦ R (A m)) (fun m ↦ (hRfixed (A m)).measurable) (R A₀) (hRfixed A₀)
    intro ψ hψ f f₀ hf
    exact hR.continuousAt.tendsto.comp ((hA.comp hψ).prodMk_nhds hf)
  have hEL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak he
  have hPL := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hRL.prodMk_nhds hEL)
  have hEndm : ∀ᶠ m in atTop,IsUnit (crossoverMatrixRowEndpointCrossMoment (P m) 1).det := by
    have hd : Continuous (fun f : M ↦ (f 1).det) :=
      (continuous_eval_const (1:unitInterval)).matrix_det
    exact ((hd.continuousAt.tendsto.comp hCov).eventually_ne hEnd.ne_zero).mono
      fun m hm ↦ isUnit_iff_ne_zero.mpr hm
  have hPair : ∀ᶠ m in atTop,(P m).map (J (A m))=((P m).map (R (A m))).prod ((P m).map e) := by
    filter_upwards [hEndm] with m hm
    let _ : IsGaussian (P m:Measure V) := hG m
    have hi := indepFun_crossoverGaussianPathTerminalRegression (P m) (hMean m) hm
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    exact hi.map_prod_eq_prod_map_map (hRfixed (A m)).measurable.aemeasurable he.measurable.aemeasurable
  have hLimit := tendsto_nhds_unique (hJL.congr' hPair) hPL
  change IndepFun (R A₀) e (Q:Measure V)
  apply (indepFun_iff_map_prod_eq_prod_map_map (hRfixed A₀).measurable.aemeasurable
    he.measurable.aemeasurable).mpr
  simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
    congrArg (fun p : ProbabilityMeasure (V×E) ↦ (p:Measure (V×E))) hLimit

def crossoverPathTerminalBridgeLaw (P : ProbabilityMeasure V) (y : E) : ProbabilityMeasure V :=
  let A := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)
  (P.map (crossoverMatrixTerminalRegressionPath A)).map
    (fun f ↦ f+crossoverGaussianRowDriverPath A y)

set_option maxHeartbeats 5800000 in
theorem continuous_crossoverPathTerminalBridgeLaw (P : ProbabilityMeasure V) :
    Continuous (crossoverPathTerminalBridgeLaw P) := by
  let A := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)
  let R := P.map (crossoverMatrixTerminalRegressionPath A)
  have hadd : Continuous (fun p : E×V ↦ p.2+crossoverGaussianRowDriverPath A p.1) :=
    continuous_snd.add ((crossoverGaussianRowDriverPath A).continuous.comp continuous_fst)
  exact (continuous_probabilityMeasure_map_of_joint_continuous hadd).comp
    (continuous_id.prodMk (continuous_const (y:=R)))

theorem crossoverPathTerminalBridgeLaw_zero (P : ProbabilityMeasure V) :
    crossoverPathTerminalBridgeLaw P 0=P.map (crossoverMatrixTerminalRegressionPath
      (crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P))) := by
  unfold crossoverPathTerminalBridgeLaw
  simp only [map_zero,add_zero]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_id

set_option maxHeartbeats 5600000 in
theorem map_crossoverPathTerminalBridgeLaw_endpoint (P : ProbabilityMeasure V)
    (hEnd : IsUnit (crossoverMatrixRowEndpointCrossMoment P 1).det) (y : E) :
    ((crossoverPathTerminalBridgeLaw P y).map (fun f : V ↦ f 1):Measure E)=Measure.dirac y := by
  let C := crossoverMatrixRowEndpointCrossMoment P
  let A := crossoverMatrixTerminalCoefficient C
  let R := crossoverMatrixTerminalRegressionPath A
  let F (f : V) := f+crossoverGaussianRowDriverPath A y
  have hF : Continuous F := continuous_id.add continuous_const
  have hR : Continuous R :=
    continuous_crossoverMatrixTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)
  have hE : Continuous (fun f : V ↦ f 1) := continuous_eval_const (1:unitInterval)
  change (((P.map R).map F).map (fun f : V ↦ f 1):Measure E)=_
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hE.measurable hF.measurable,
    Measure.map_map (hE.measurable.comp hF.measurable) hR.measurable]
  have hEq : ((fun f : V ↦ f 1) ∘ F) ∘ R=fun _ ↦ y := by
    funext f
    change R f 1+crossoverGaussianRowDriverPath A y 1=y
    rw [crossoverMatrixTerminalRegressionPath_endpoint C hEnd f,zero_add,crossoverGaussianRowDriverPath_apply]
    change WithLp.toLp 2 ((C 1*(C 1)⁻¹) *ᵥ y.ofLp)=y
    rw [Matrix.mul_nonsing_inv _ hEnd,Matrix.one_mulVec,WithLp.toLp_ofLp]
  rw [hEq,Measure.map_const,measure_univ,one_smul]

set_option maxHeartbeats 7300000 in
theorem crossoverPathTerminalBridgeLaw_disintegrates (P : ProbabilityMeasure V)
    (hI : IndepFun (crossoverMatrixTerminalRegressionPath
      (crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)))
      (fun f : V ↦ f 1) (P:Measure V))
    (s : Set (V×E)) (hs : MeasurableSet s) :
    ((P.map (fun f : V ↦ (f,f 1))):Measure (V×E)) s=
      ∫⁻ y,(crossoverPathTerminalBridgeLaw P y:Measure V) ((fun f ↦ (f,y)) ⁻¹' s)
        ∂((P.map (fun f : V ↦ f 1)):Measure E) := by
  let μ : Measure V := P
  let A := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)
  let R := crossoverMatrixTerminalRegressionPath A
  let U := crossoverGaussianRowDriverPath A
  let e (f : V) := f 1
  let F (p : V×E) := (p.1+U p.2,p.2)
  have hR : Continuous R :=
    continuous_crossoverMatrixTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)
  have he : Continuous e := continuous_eval_const (1:unitInterval)
  have hF : Continuous F := (continuous_fst.add (U.continuous.comp continuous_snd)).prodMk continuous_snd
  have hFE : (fun f : V ↦ (f,e f))=F ∘ (fun f ↦ (R f,e f)) := by
    funext f
    change (f,e f)=(R f+U (e f),e f)
    congr 1
    ext t i
    change (f t) i=(f t) i-(U (e f) t) i+(U (e f) t) i
    ring
  have hMap : μ.map (fun f : V ↦ (f,e f))=((μ.map R).prod (μ.map e)).map F := by
    rw [hFE,← Measure.map_map hF.measurable (hR.measurable.prodMk he.measurable),
      hI.map_prod_eq_prod_map_map hR.measurable.aemeasurable he.measurable.aemeasurable]
  simp only [ProbabilityMeasure.toMeasure_map]
  change (μ.map (fun f : V ↦ (f,e f))) s=
    ∫⁻ y,(crossoverPathTerminalBridgeLaw P y:Measure V) ((fun f ↦ (f,y)) ⁻¹' s) ∂(μ.map e)
  rw [hMap,Measure.map_apply hF.measurable hs,Measure.prod_apply_symm (hF.measurable hs)]
  apply lintegral_congr
  intro y
  let G (f : V) := f+U y
  have hG : Measurable G := (continuous_id.add continuous_const).measurable
  have hSec : Measurable (fun f : V ↦ (f,y)) := measurable_id.prodMk measurable_const
  change (μ.map R) ((fun f : V ↦ (f,y)) ⁻¹' (F ⁻¹' s))=
    (((P.map R).map G):Measure V) ((fun f : V ↦ (f,y)) ⁻¹' s)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,Measure.map_apply hG (hSec hs)]
  rfl

section Brownian

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "W[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 8500000 in
theorem indepFun_crossoverBrownianShearFiber_terminalRegression (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→W[k]) (hw : Continuous w) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    (hPos : (T • crossoverBrownianShearIntegratedGram k w).PosDef) :
    IndepFun (crossoverMatrixTerminalRegressionPath
      (crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)))
      (fun f : V[k] ↦ f 1) (P:Measure V[k]) := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ:Set unitInterval).Nonempty)
    (continuous_norm.comp hw).continuousOn
  obtain ⟨B,_,hFour⟩ := exists_crossoverBrownianShearMesh_path_fourth_le k hT
  have hMom := hFour (norm_nonneg (w u)) w (fun s ↦ hu (mem_univ s))
  have hCov := tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth hWeak (Eventually.of_forall hMom)
  apply indepFun_crossoverPathTerminalRegression_of_weak hWeak hCov
  · rw [crossoverBrownianShearFiber_endpoint_gram k hT w hw hWeak]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  · intro m
    let a (i : Fin (m+1)) := crossoverGridEndpoint m i.castSucc
    let b (i : Fin (m+1)) := crossoverGridEndpoint m i.succ
    exact isGaussian_crossoverBrownianMatrixMeshLaw T a b
      (fun i ↦ gaussianComplexMatrixRealification (w (a i))ᴴ)
  · intro m j
    let a (i : Fin (m+1)) := crossoverGridEndpoint m i.castSucc
    let b (i : Fin (m+1)) := crossoverGridEndpoint m i.succ
    exact integral_crossoverBrownianMatrixMesh_endpoint hT.le a b
      (fun i ↦ gaussianComplexMatrixRealification (w (a i))ᴴ) j

set_option maxHeartbeats 6900000 in
theorem crossoverBrownianShearFiber_disintegrates (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→W[k]) (hw : Continuous w) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    (hPos : (T • crossoverBrownianShearIntegratedGram k w).PosDef)
    (s : Set (V[k]×E[k])) (hs : MeasurableSet s) :
    let A := T • crossoverBrownianShearIntegratedGram k w
    ((P.map (fun f : V[k] ↦ (f,f 1))):Measure (V[k]×E[k])) s=
      ∫⁻ y,(crossoverPathTerminalBridgeLaw P y:Measure V[k]) ((fun f ↦ (f,y)) ⁻¹' s)
        ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (crossoverShearEndpointDensity A y))) := by
  intro A
  rw [← map_crossoverBrownianShearFiber_endpoint_eq_density k hT w hw hWeak hPos]
  exact crossoverPathTerminalBridgeLaw_disintegrates P
    (indepFun_crossoverBrownianShearFiber_terminalRegression k hT w hw hWeak hPos) s hs

end Brownian

end NHBandPoisson
