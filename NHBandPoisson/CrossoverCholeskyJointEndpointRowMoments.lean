module

public import NHBandPoisson.CrossoverCholeskyJointEndpointRow
public import NHBandPoisson.CrossoverCholeskyDiagonalExpMoment
public import NHBandPoisson.CrossoverCholeskyRowReturnBound

/-! Exponential log-diagonal moments pass through each endpoint
density row with bounds independent of the shear endpoint. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ

theorem norm_crossoverAppendLogPath_le (k : ℕ) (a : C(unitInterval,Fin k→ℝ)) (b : P) :
    ‖crossoverAppendLogPath k (a,b)‖≤‖a‖+‖b‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖Fin.snoc (α:=fun _ ↦ ℝ) (a t) (b t) i‖≤_
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact (b.norm_coe_le_norm t).trans (le_add_of_nonneg_left (norm_nonneg _))
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact ((norm_le_pi_norm (a t) i).trans (a.norm_coe_le_norm t)).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem lintegral_exp_norm_crossoverCholeskyJointEndpointRowKernel_le
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) (v : ℝ) (x : X[k]) (y : ℝ) (z : E[k])
    {a : ℝ} (ha : 0≤a) :
    (∫⁻ p : X[k+1],ENNReal.ofReal (Real.exp (a*‖p.1‖)) ∂
      crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z))≤
        ENNReal.ofReal (crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0 *
          Real.exp ((a+2*(k:ℝ))*‖x.1‖))*
          (∫⁻ b : P,ENNReal.ofReal (Real.exp ((a+2*(k:ℝ))*‖b‖)) ∂
            crossoverCholeskyDiagonalEndpointDensityKernel T v y) := by
  let g (p : X[k+1]) := ENNReal.ofReal (Real.exp (a*‖p.1‖))
  let D := crossoverCholeskyDiagonalEndpointDensityKernel T v y
  let K (b : P) := crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z)
  let A := crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0
  let c := a+2*(k:ℝ)
  let H := ENNReal.ofReal (A*Real.exp (c*‖x.1‖))
  let f (b : P) := ENNReal.ofReal (Real.exp (c*‖b‖))
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hK : Measurable K := (crossoverCholeskyRowEndpointDensityKernel k hk hT).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hA : 0≤A := by unfold A crossoverShearEndpointDensity; positivity
  change (∫⁻ p,g p ∂crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z))≤H*∫⁻ b,f b ∂D
  rw [crossoverCholeskyJointEndpointRowKernel_apply,Measure.lintegral_bind hK.aemeasurable hg.aemeasurable,
    ← lintegral_const_mul H hf]
  apply lintegral_mono
  intro b
  let F (u : V[k]) := crossoverQuadraticStateExtend k ((x,b),u)
  let Q := crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT (x,b)) z
  have hF : Measurable F := (continuous_crossoverQuadraticStateExtend k).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hD : 0≤crossoverCholeskyRowEndpointDensity k hT ((x,b),z) := by
    unfold crossoverCholeskyRowEndpointDensity crossoverShearEndpointDensity
    positivity
  change (∫⁻ p,g p ∂crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z))≤H*f b
  rw [crossoverCholeskyRowEndpointDensityKernel_apply,lintegral_smul_measure,smul_eq_mul,
    crossoverPinnedCholeskyRowKernel_apply]
  change ENNReal.ofReal (crossoverCholeskyRowEndpointDensity k hT ((x,b),z))*
    (∫⁻ p,g p ∂(Q:Measure V[k]).map F)≤H*f b
  rw [lintegral_map hg hF]
  have hRead : (fun u ↦ g (F u))=
      fun _ : V[k] ↦ ENNReal.ofReal (Real.exp (a*‖crossoverAppendLogPath k (x.1,b)‖)) := rfl
  rw [hRead,lintegral_const,measure_univ,mul_one,← ENNReal.ofReal_mul hD]
  unfold H f
  rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hRet := crossoverCholeskyRowEndpointDensity_le_logPaths hk hT x b z
  have hLog := norm_crossoverAppendLogPath_le k x.1 b
  have hExp : Real.exp (a*‖crossoverAppendLogPath k (x.1,b)‖)≤Real.exp (a*(‖x.1‖+‖b‖)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLog ha)
  calc
    _ ≤ (A*Real.exp (2*(k:ℝ)*(‖x.1‖+‖b‖)))*Real.exp (a*(‖x.1‖+‖b‖)) :=
      mul_le_mul hRet hExp (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      conv_lhs => rw [mul_assoc,← Real.exp_add]
      conv_rhs => rw [mul_assoc,← Real.exp_add]
      congr 2
      unfold c
      ring

end NHBandPoisson
