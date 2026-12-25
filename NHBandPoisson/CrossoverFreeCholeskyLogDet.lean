module

public import NHBandPoisson.CrossoverFreeCholeskyConeReadout
public import NHBandPoisson.CrossoverCholeskyDiagonalEvaluation

/-! The diagonal marginal of the unpinned Cholesky recursion
gives the Gaussian log-determinant at each time. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

def crossoverCholeskyLogDetEval (k : ℕ) (t : unitInterval) (x : X[k]) : ℝ :=
  2*(∑ i,x.1 t i)

theorem continuous_crossoverCholeskyLogDetEval (k : ℕ) (t : unitInterval) :
    Continuous (crossoverCholeskyLogDetEval k t) := by
  have h (i : Fin k) : Continuous (fun x : X[k] ↦ x.1 t i) :=
    (continuous_apply i).comp ((continuous_eval_const t).comp continuous_fst)
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ h i)

theorem crossoverCholeskyLogDetEval_extend {k : ℕ} (t : unitInterval) (x : (X[k]×P)×V[k]) :
    crossoverCholeskyLogDetEval (k+1) t (crossoverQuadraticStateExtend k x)=
      crossoverCholeskyLogDetEval k t x.1.1+2*x.1.2 t := by
  simp only [crossoverCholeskyLogDetEval,crossoverQuadraticStateExtend,crossoverAppendLogPath,
    ContinuousMap.coe_mk,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  ring

set_option maxHeartbeats 7000000 in
theorem map_crossoverFreeCholeskyRankStep_logDet {T : ℝ} (hT : 0<T) (k : ℕ)
    (v : ℝ) (μ : ProbabilityMeasure X[k]) (t : unitInterval) :
    ((crossoverFreeCholeskyRankStep k hT v μ:Measure X[k+1]).map (crossoverCholeskyLogDetEval (k+1) t))=
      (((μ:Measure X[k]).map (crossoverCholeskyLogDetEval k t)).prod
        (gaussianReal (2*T*v*(t:ℝ)) (T*(t:ℝ)).toNNReal)).map (fun z : ℝ×ℝ ↦ z.1+z.2) := by
  let K := crossoverCholeskyDiagonalFreePathLaw T v
  let S := crossoverCholeskyLogDetEval k t
  let A := crossoverCholeskyLogDetEval (k+1) t
  let R (f : P) := (2:ℝ)*f t
  let E (z : ℝ×ℝ) := z.1+z.2
  have hS : Measurable S := (continuous_crossoverCholeskyLogDetEval k t).measurable
  have hA : Measurable A := (continuous_crossoverCholeskyLogDetEval (k+1) t).measurable
  have hR : Measurable R := measurable_const.mul (continuous_eval_const t).measurable
  have hE : Measurable E := measurable_fst.add measurable_snd
  have hMap : (K:Measure P).map R=gaussianReal (2*T*v*(t:ℝ)) (T*(t:ℝ)).toNNReal :=
    map_crossoverCholeskyDiagonalFreePathLaw_doubleEval hT.le v t
  change ((crossoverFreeCholeskyRankStep k hT v μ:Measure X[k+1]).map A)=_
  rw [← hMap,Measure.map_prod_map _ _ hS hR,Measure.map_map hE (hS.prodMap hR)]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hA]
  erw [lintegral_crossoverFreeCholeskyRankStep k hT v μ (f ∘ A) (hf.comp hA),
    lintegral_map hf (hE.comp (hS.prodMap hR)),← ProbabilityMeasure.toMeasure_prod]
  apply lintegral_congr
  intro x
  have h (z : V[k]) : f (A (crossoverQuadraticStateExtend k (x,z)))=f (S x.1+R x.2) :=
    congrArg f (crossoverCholeskyLogDetEval_extend t (x,z))
  simp_rw [Function.comp_apply,h,lintegral_const,measure_univ,mul_one]
  rfl

set_option maxHeartbeats 7200000 in
theorem map_crossoverFreeCholeskyState_logDet {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ)
    (t : unitInterval) :
    ((crossoverFreeCholeskyState hT v k:Measure X[k+1]).map (crossoverCholeskyLogDetEval (k+1) t))=
      gaussianReal (2*T*(t:ℝ)*(∑ i : Fin (k+1),v i.val)) (((k+1:ℕ):ℝ)*T*(t:ℝ)).toNNReal := by
  induction k with
  | zero =>
    unfold crossoverFreeCholeskyState
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_crossoverCholeskyLogDetEval 1 t).measurable
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable]
    have h : crossoverCholeskyLogDetEval 1 t ∘
        (fun f : P ↦ (crossoverRankOneLogVector f,crossoverRankOnePositivePath f))=
        fun f ↦ 2*f t := by
      funext f
      simp [crossoverCholeskyLogDetEval,crossoverRankOneLogVector]
    rw [h,map_crossoverCholeskyDiagonalFreePathLaw_doubleEval hT.le]
    have hSum : (∑ i : Fin (0+1),v i.val)=v 0 := Fin.sum_univ_one (fun i : Fin 1 ↦ v i.val)
    rw [hSum]
    norm_num
    congr 1
    ring
  | succ k ih =>
    unfold crossoverFreeCholeskyState
    rw [map_crossoverFreeCholeskyRankStep_logDet,ih]
    change Measure.conv
      (gaussianReal (2*T*(t:ℝ)*(∑ i : Fin (k+1),v i.val)) (((k+1:ℕ):ℝ)*T*(t:ℝ)).toNNReal)
      (gaussianReal (2*T*v (k+1)*(t:ℝ)) (T*(t:ℝ)).toNNReal)=_
    have hSum : (∑ i : Fin (k+1+1),v i.val)=(∑ i : Fin (k+1),v i.val)+v (k+1) := by
      exact Fin.sum_univ_castSucc (fun i : Fin (k+1+1) ↦ v i.val)
    rw [gaussianReal_conv_gaussianReal,hSum]
    congr 1
    · ring
    · apply NNReal.eq
      have ht : (0:ℝ)≤(t:ℝ) := t.property.1
      have hT₀ : 0≤T := hT.le
      rw [NNReal.coe_add,Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      push_cast
      ring

theorem sum_crossoverFreeWeylDrifts (k : ℕ) :
    (∑ i : Fin (k+1),((k:ℝ)-2*(i.val:ℝ))/4)=0 := by
  let f (i : Fin (k+1)) := ((k:ℝ)-2*(i.val:ℝ))/4
  have h (i : Fin (k+1)) : f i.rev= -f i := by
    have hi : i.val≤k := Nat.le_of_lt_succ i.isLt
    dsimp only [f]
    rw [Fin.val_rev,show k+1-(i.val+1)=k-i.val by omega,Nat.cast_sub hi]
    ring
  have he : (∑ i : Fin (k+1),f i.rev)=∑ i,f i := Equiv.sum_comp Fin.revPerm f
  simp_rw [h,Finset.sum_neg_distrib] at he
  change (∑ i,f i)=0
  linarith

theorem map_crossoverFreeWeylConePathLaw_logDet {T : ℝ} (hT : 0<T) (k : ℕ)
    (t : unitInterval) :
    ((crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])).map
      (fun F ↦ Real.log (F t).det.re))=
      gaussianReal 0 (((k+1:ℕ):ℝ)*T*(t:ℝ)).toNNReal := by
  let E (F : C(unitInterval,M[k+1])) := Real.log (F t).det.re
  have hE : Measurable E :=
    Real.measurable_log.comp (Complex.continuous_re.comp
      ((continuous_eval_const t).matrix_det)).measurable
  have hF : Measurable (crossoverCholeskyConeReadout (k+1)) :=
    (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hRead : E ∘ crossoverCholeskyConeReadout (k+1)=crossoverCholeskyLogDetEval (k+1) t := by
    funext x
    change Real.log (crossoverCholeskyConeReadout (k+1) x t).det.re=_
    rw [det_crossoverCholeskyConeReadout,Complex.ofReal_re,Real.log_exp]
    rfl
  unfold crossoverFreeWeylConePathLaw
  change ((((crossoverFreeWeylCholeskyState hT k).map (crossoverCholeskyConeReadout (k+1))):
    Measure C(unitInterval,M[k+1])).map E)=_
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map hE hF,hRead,crossoverFreeWeylCholeskyState,
    map_crossoverFreeCholeskyState_logDet,sum_crossoverFreeWeylDrifts,mul_zero]

end NHBandPoisson
