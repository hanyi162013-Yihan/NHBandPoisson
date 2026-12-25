module

public import NHBandPoisson.CrossoverFreeGaussianRingEndpoint
public import NHBandPoisson.CrossoverGaussianWindingPathLimit

/-! The free cyclic Gaussian drivers converge to Brownian motion at
the effective bulk time. The endpoint splits exactly from the
centered bridge before passing to the limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverGaussianEndpointLaw (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 t.toNNReal,inferInstance⟩

def crossoverFreeGaussianRingPathLaw (q W : ℝ) (l : ℕ) : ProbabilityMeasure P :=
  let μ := quadraticRingReferenceGaussian q W (l+1)
  let _ : IsProbabilityMeasure μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  observationLaw μ (quadraticOpenInterpolatedPath l 1).continuous.measurable

private theorem quadraticRingReferenceGaussian_map_centered_unscaled (q : ℝ) {W : ℝ}
    (hW : 0<W) (l : ℕ) :
    (quadraticRingReferenceGaussian q W (l+1)).map (quadraticRingInterpolatedPath (l+1) 1)=
      (((quadraticRingInterpolatedPathLaw q W (l+1)).map
        (fun f : P ↦ Real.sqrt ((l+1:ℝ)/W) • f)) : Measure P) := by
  let c := Real.sqrt ((l+1:ℝ)/W)
  let d := Real.sqrt (W/((l+1:ℕ):ℝ))
  have hL : 0<(l+1:ℝ) := by positivity
  have hcd : c*d=1 := by
    have hCast : ((l+1:ℕ):ℝ)=(l+1:ℝ) := by push_cast; rfl
    unfold c d
    rw [hCast,← Real.sqrt_mul (by positivity : 0≤(l+1:ℝ)/W)]
    rw [show (l+1:ℝ)/W*(W/(l+1:ℝ))=1 by field_simp [hL.ne',hW.ne'],Real.sqrt_one]
  rw [ProbabilityMeasure.toMeasure_map]
  change _=((quadraticRingReferenceGaussian q W (l+1)).map (quadraticRingInterpolatedPath (l+1) d)).map
    (fun f : P ↦ c • f)
  have hC : Measurable (fun f : P ↦ c • f) := (continuous_id.const_smul c).measurable
  rw [Measure.map_map hC (quadraticRingInterpolatedPath (l+1) d).continuous.measurable]
  congr 1
  funext x
  ext t
  rw [Function.comp_apply,ContinuousMap.smul_apply,smul_eq_mul,
    quadraticRingInterpolatedPath_apply,quadraticRingInterpolatedPath_apply,← mul_assoc,hcd]

set_option maxHeartbeats 4600000 in
theorem crossoverFreeGaussianRingPathLaw_eq_centered_add_endpoint {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (l : ℕ) :
    crossoverFreeGaussianRingPathLaw q W l =
      (((quadraticRingInterpolatedPathLaw q W (l+1)).map
        (fun f : P ↦ Real.sqrt ((l+1:ℝ)/W) • f)).prod
          (crossoverGaussianEndpointLaw (3*((l+1:ℕ):ℝ)/(2*W*(1-q))))).map
        openBulkPathFromEndpoint := by
  let μ := quadraticRingReferenceGaussian q W (l+1)
  let T := quadraticRingInterpolatedPath (l+1) 1
  let S := quadraticOpenEndpointSum l
  let F (x : EuclideanSpace ℝ (Fin (l+1))) := (T x,S x)
  have hF : Measurable F := T.continuous.measurable.prodMk S.continuous.measurable
  let : IsProbabilityMeasure (quadraticRingReferenceGaussian q W (l+1)) := by
    unfold quadraticRingReferenceGaussian
    infer_instance
  have hI := (indepFun_quadraticRingCenteredPath_endpoint hq hδ hδ' hBulk hW l 1).map_prod_eq_prod_map_map
    T.continuous.measurable.aemeasurable S.continuous.measurable.aemeasurable
  change μ.map F=(μ.map T).prod (μ.map S) at hI
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change μ.map (quadraticOpenInterpolatedPath l 1)=
    ((((quadraticRingInterpolatedPathLaw q W (l+1)).map
        (fun f : P ↦ Real.sqrt ((l+1:ℝ)/W) • f) : ProbabilityMeasure P) : Measure P).prod
          (gaussianReal 0 (3*((l+1:ℕ):ℝ)/(2*W*(1-q))).toNNReal)).map openBulkPathFromEndpoint
  rw [← map_quadraticRingReferenceGaussian_endpoint hq hδ hδ' hBulk hW l,
    ← quadraticRingReferenceGaussian_map_centered_unscaled q hW l,← hI,
    Measure.map_map continuous_openBulkPathFromEndpoint.measurable hF]
  congr 1
  funext x
  rw [quadraticOpenInterpolatedPath_eq_centered_add_endpoint]
  simp only [F,T,S,Function.comp_apply,one_mul]

theorem continuous_crossoverGaussianEndpointLaw : Continuous crossoverGaussianEndpointLaw := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
  have hCont := continuous_probabilityMeasure_map_of_joint_continuous
    (T:=fun p : ℝ×ℝ ↦ Real.sqrt p.1*p.2)
    ((Real.continuous_sqrt.comp continuous_fst).mul continuous_snd)
  have h : Continuous (fun t : ℝ ↦ ν.map (fun x : ℝ ↦ Real.sqrt t*x)) :=
    hCont.comp (continuous_id.prodMk continuous_const)
  refine h.congr fun t ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt t*x)=gaussianReal 0 t.toNNReal
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.coe_injective
  rw [mul_one,NNReal.coe_mk,Real.sq_sqrt',Real.coe_toNNReal']

set_option maxHeartbeats 4800000 in
theorem tendsto_crossoverFreeGaussianRingPathLaw
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*τ/(2*(1-q₀))
    Tendsto (fun n ↦ crossoverFreeGaussianRingPathLaw (q n) (W n) (l n)) atTop
      (𝓝 (((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
        openBulkPathFromEndpoint)) := by
  intro t
  let B := crossoverBrownianBridgePathLaw t
  have hId : B.map (fun f : P ↦ f)=B := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_id
  have hZero : crossoverWindingPath 0=0 := by simp [crossoverWindingPath]
  have hC := tendsto_crossoverGaussianWindingPathLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio 0
  change Tendsto _ atTop (𝓝 (B.map _)) at hC
  simp only [hZero,add_zero,hId] at hC
  have hV : Tendsto (fun n ↦ 3*((l n+1:ℕ):ℝ)/(2*W n*(1-q n))) atTop (𝓝 t) := by
    have h := (hRatio.const_mul 3).div ((tendsto_const_nhds.sub hQL).const_mul 2)
      (by linarith : 2*(1-q₀)≠0)
    refine h.congr fun n ↦ ?_
    change 3*((l n+1:ℝ)/W n)/(2*(1-q n))=3*((l n+1:ℕ):ℝ)/(2*W n*(1-q n))
    push_cast
    field_simp [(hW n).ne',show 1-q n≠0 by linarith [hBulk n]]
  have hEnd := continuous_crossoverGaussianEndpointLaw.continuousAt.tendsto.comp hV
  have hP := (ProbabilityMeasure.continuous_map continuous_openBulkPathFromEndpoint).continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hC.prodMk_nhds hEnd))
  refine hP.congr fun n ↦ ?_
  exact (crossoverFreeGaussianRingPathLaw_eq_centered_add_endpoint (hq n) hδ hδ' (hBulk n) (hW n) (l n)).symm

end NHBandPoisson
