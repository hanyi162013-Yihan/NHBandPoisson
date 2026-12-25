module

public import NHBandPoisson.CrossoverCyclicBridgeCovariance
public import NHBandPoisson.CrossoverScalarReturnNormalization

/-! The Brownian bridge sampled at a cyclic mesh is invariant under
changing the anchor and subtracting its value at that anchor. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 12800000 in
theorem map_crossoverBrownianBridge_grid_reanchored {T : ℝ} (hT : 0≤T)
    (m : ℕ) (r : Fin (m+1)) :
    let G (p : P) (i : Fin (m+1)) := p (crossoverGridEndpoint m i.castSucc)
    let μ := (crossoverBrownianBridgePathLaw T:Measure P).map G
    μ.map (crossoverCyclicRelog (Equiv.addLeft r) r)=μ := by
  intro G μ
  let I := Fin (m+1)
  let E := EuclideanSpace ℝ I
  let t (i : I) := crossoverGridEndpoint m i.castSucc
  let Z (p : P) : E := WithLp.toLp 2 (G p)
  let d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)
  let U : E→L[ℝ] (I→ℝ) := ContinuousLinearMap.pi fun i : I ↦
    EuclideanSpace.proj (r+i)-EuclideanSpace.proj r
  let L : E→L[ℝ]E := d.symm.toContinuousLinearMap.comp U
  let S := crossoverBridgeCovariance T t
  let Q := multivariateGaussian (0:E) S
  let ρ : Measure P := crossoverBrownianBridgePathLaw T
  have hG : Continuous G := continuous_pi fun i ↦ continuous_eval_const (t i)
  have hZ : Continuous Z := (PiLp.continuous_toLp 2 _).comp hG
  obtain ⟨hS,hρ⟩ := hasCrossoverBrownianBridgeMarginals_pathLaw hT m t
  change ρ.map Z=Q at hρ
  have hL (x : E) (i : I) : L x i=x (r+i)-x r := rfl
  have hX (i : I) : MemLp (fun x : E ↦ x i) 2 Q := by
    let e : E→L[ℝ]ℝ := EuclideanSpace.proj i
    exact (IsGaussian.memLp_two_id (μ:=Q)).continuousLinearMap_comp e
  have hInv : Q.map L=Q := by
    apply IsGaussian.ext
    · change (∫ x : E,x ∂Q.map L)=(∫ x : E,x ∂Q)
      have hMean : (∫ x : E,x ∂Q)=0 := integral_id_multivariateGaussian
      rw [ContinuousLinearMap.integral_id_map (IsGaussian.integrable_id (μ:=Q)) L,hMean,map_zero]
    rw [← ContinuousLinearMap.toBilinForm_inj]
    apply LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis
    intro i j
    change covarianceBilin (Q.map L) (EuclideanSpace.basisFun I ℝ i) (EuclideanSpace.basisFun I ℝ j)=
      covarianceBilin Q (EuclideanSpace.basisFun I ℝ i) (EuclideanSpace.basisFun I ℝ j)
    have hRead : (L:E→E)=(fun x : E ↦ WithLp.toLp 2 (fun i : I ↦ x (r+i)-x r)) := by
      funext x
      ext i
      exact hL x i
    let Y (i : I) (x : E) := x (r+i)-x r
    have hY (i : I) : MemLp (Y i) 2 Q := (hX (r+i)).sub (hX r)
    have hCov := covarianceBilin_apply_basisFun hY i j
    change covarianceBilin (Q.map (fun x : E ↦ WithLp.toLp 2 (fun i : I ↦ x (r+i)-x r)))
      (EuclideanSpace.basisFun I ℝ i) (EuclideanSpace.basisFun I ℝ j)=
        covariance (fun x : E ↦ x (r+i)-x r) (fun x : E ↦ x (r+j)-x r) Q at hCov
    rw [hRead,hCov]
    rw [covariance_fun_sub_fun_sub (hX (r+i)) (hX r) (hX (r+j)) (hX r)]
    change covariance (fun x : E ↦ x (r+i)) (fun x ↦ x (r+j)) Q-
      covariance (fun x : E ↦ x (r+i)) (fun x ↦ x r) Q-
      covariance (fun x : E ↦ x r) (fun x ↦ x (r+j)) Q+
      covariance (fun x : E ↦ x r) (fun x ↦ x r) Q=_
    have hCoord (a b : I) : covariance (fun x : E ↦ x a) (fun x : E ↦ x b) Q=S a b :=
      covariance_eval_multivariateGaussian (μ:=(0:E)) hS a b
    have hB : covarianceBilin Q (EuclideanSpace.basisFun I ℝ i) (EuclideanSpace.basisFun I ℝ j)=S i j := by
      rw [covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ:=Q))]
      simpa only [id_eq,EuclideanSpace.basisFun_inner] using hCoord i j
    rw [hCoord,hCoord,hCoord,hCoord,hB]
    simp only [S,crossoverBridgeCovariance,Matrix.of_apply]
    have h := crossoverBridgeGrid_kernel_reanchored m r i j
    change unitIntervalBridgeCovarianceKernel (t (r+i)) (t (r+j))-
      unitIntervalBridgeCovarianceKernel (t (r+i)) (t r)-
      unitIntervalBridgeCovarianceKernel (t r) (t (r+j))+
      unitIntervalBridgeCovarianceKernel (t r) (t r)=_ at h
    linear_combination T*h
  let F := crossoverCyclicRelog (Equiv.addLeft r) r
  have hF : Measurable F := measurable_crossoverCyclicRelog _ _
  have hC : F ∘ G=(d:E→I→ℝ) ∘ (L:E→E) ∘ Z := by
    funext p i
    change p (t (r+i))-p (t r)=L (Z p) i
    exact (hL (Z p) i).symm
  change (ρ.map G).map F=ρ.map G
  rw [Measure.map_map hF hG.measurable,hC,← Measure.map_map d.continuous.measurable
    (L.continuous.measurable.comp hZ.measurable),← Measure.map_map L.continuous.measurable hZ.measurable,
    hρ,hInv,← hρ,Measure.map_map d.continuous.measurable hZ.measurable]
  rfl

end NHBandPoisson
