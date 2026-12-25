module

public import NHBandPoisson.CrossoverCholeskyEndpointDensity
public import NHBandPoisson.CrossoverCholeskyJointEndpointRowMoments
public import NHBandPoisson.GaussianQuadraticIntervalBound

/-! The complete endpoint density kernels have uniform exponential
log-path moments on bounded sets of diagonal endpoints. The bound
holds uniformly over every shear endpoint. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverCholeskyBoundedDiagonalEndpoints (R : ℝ) : (k : ℕ)→Y[k]→Prop
  | 0 => fun y ↦ |y|≤R
  | k+1 => fun p ↦ crossoverCholeskyBoundedDiagonalEndpoints R k p.1 ∧ |p.2.1|≤R

private theorem exists_lintegral_exp_norm_crossoverCholeskyDiagonalEndpointDensityKernel_bound
    (T v R : ℝ) {a : ℝ} (ha : 0≤a) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ y, |y|≤R →
      (∫⁻ f : P,ENNReal.ofReal (Real.exp (a*‖f‖)) ∂crossoverCholeskyDiagonalEndpointDensityKernel T v y)≤C := by
  let F (f : P) := Real.exp (a*‖f‖)
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let C := ENNReal.ofReal (gaussianRealDensityUpperBound (T/4).toNNReal) *
    ENNReal.ofReal (Real.exp (a*R)) * (∫⁻ f,ENNReal.ofReal (F f) ∂μ)
  have hFin : (∫⁻ f,ENNReal.ofReal (F f) ∂μ)≠⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T a)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨C,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hFin,?_⟩
  intro y hy
  apply (lintegral_exp_norm_crossoverCholeskyDiagonalEndpointDensityKernel_le T v y ha).trans
  unfold C
  exact mul_le_mul' (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_densityUpperBound _ _ _))
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy ha)))) le_rfl

theorem exists_lintegral_exp_norm_crossoverCholeskyEndpointDensityKernel_bound {T : ℝ} (hT : 0<T)
    (v : ℕ→ℝ) (R : ℝ) (k : ℕ) {a : ℝ} (ha : 0≤a) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ p : Y[k], crossoverCholeskyBoundedDiagonalEndpoints R k p →
      (∫⁻ x : X[k+1],ENNReal.ofReal (Real.exp (a*‖x.1‖)) ∂crossoverCholeskyEndpointDensityKernel hT v k p)≤C := by
  induction k generalizing a with
  | zero =>
    obtain ⟨C,hC,hBound⟩ :=
      exists_lintegral_exp_norm_crossoverCholeskyDiagonalEndpointDensityKernel_bound T (v 0) R ha
    refine ⟨C,hC,?_⟩
    intro p hp
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    let g (x : X[1]) := ENNReal.ofReal (Real.exp (a*‖x.1‖))
    have hF : Measurable F :=
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    have hg : Measurable g := by unfold g; fun_prop
    change (∫⁻ x,g x ∂((crossoverCholeskyDiagonalEndpointDensityKernel T (v 0)).map F) p)≤C
    rw [Kernel.map_apply _ hF,lintegral_map hg hF]
    apply le_trans _ (hBound p hp)
    apply lintegral_mono
    intro f
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ha
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact f.norm_coe_le_norm t
  | succ k ih =>
    let j := k+1
    let c := a+2*(j:ℝ)
    have hc : 0≤c := by unfold c; positivity
    obtain ⟨C,hC,hCbd⟩ := ih hc
    obtain ⟨D,hD,hDbd⟩ :=
      exists_lintegral_exp_norm_crossoverCholeskyDiagonalEndpointDensityKernel_bound T (v j) R hc
    let A := crossoverShearEndpointDensity ((T/2) • (1:R[j])) 0
    have hA : 0≤A := by unfold A crossoverShearEndpointDensity; positivity
    refine ⟨(ENNReal.ofReal A*D)*C,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) hC,?_⟩
    intro p hp
    let ν := crossoverCholeskyEndpointDensityKernel hT v k p.1
    let K (x : X[j]) := crossoverCholeskyJointEndpointRowKernel j (Nat.succ_pos k) hT (v j)
      ((x,p.2.1),p.2.2)
    let g (x : X[j+1]) := ENNReal.ofReal (Real.exp (a*‖x.1‖))
    let f (x : X[j]) := ENNReal.ofReal (Real.exp (c*‖x.1‖))
    have hK : Measurable K := (crossoverCholeskyJointEndpointRowKernel j _ hT (v j)).measurable.comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    have hg : Measurable g := by unfold g; fun_prop
    have hf : Measurable f := by unfold f; fun_prop
    have hp₀ : crossoverCholeskyBoundedDiagonalEndpoints R k p.1 := hp.1
    have hp₁ : |p.2.1|≤R := hp.2
    rw [crossoverCholeskyEndpointDensityKernel_succ_apply]
    change (∫⁻ x,g x ∂ν.bind K)≤_
    rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable]
    apply le_trans _ (mul_le_mul' le_rfl (hCbd p.1 hp₀))
    rw [← lintegral_const_mul _ hf]
    apply lintegral_mono
    intro x
    change (∫⁻ w,g w ∂K x)≤(ENNReal.ofReal A*D)*f x
    have h := lintegral_exp_norm_crossoverCholeskyJointEndpointRowKernel_le j (Nat.succ_pos k) hT
      (v j) x p.2.1 p.2.2 ha
    refine h.trans ?_
    change ENNReal.ofReal (A*Real.exp (c*‖x.1‖))*_≤_
    rw [ENNReal.ofReal_mul hA]
    unfold f
    rw [mul_right_comm]
    exact mul_le_mul' (mul_le_mul' le_rfl (hDbd _ hp₁)) le_rfl

end NHBandPoisson
