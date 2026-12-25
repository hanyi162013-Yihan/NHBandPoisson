module

public import NHBandPoisson.CrossoverBrownianFreeScale
public import NHBandPoisson.CrossoverFreeCholeskyLogDet

/-! The log determinant of the unpinned cone candidate is a free
Brownian path with the rank times the scalar variance parameter. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

def crossoverCholeskyLogDetPath (k : ℕ) (x : X[k]) : P :=
  ⟨fun t ↦ crossoverCholeskyLogDetEval k t x,
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp x.1.continuous)⟩

theorem continuous_crossoverCholeskyLogDetPath (k : ℕ) :
    Continuous (crossoverCholeskyLogDetPath k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).comp (continuous_fst.fst.eval continuous_snd))

theorem crossoverCholeskyLogDetPath_extend {k : ℕ} (x : (X[k]×P)×V[k]) :
    crossoverCholeskyLogDetPath (k+1) (crossoverQuadraticStateExtend k x)=
      crossoverCholeskyLogDetPath k x.1.1+(2:ℝ) • x.1.2 := by
  apply ContinuousMap.ext
  intro t
  exact crossoverCholeskyLogDetEval_extend t x

theorem map_crossoverCholeskyDiagonalFreePathLaw_double (T v : ℝ) :
    (crossoverCholeskyDiagonalFreePathLaw T v:Measure P).map (fun f ↦ (2:ℝ) • f)=
      (crossoverBrownianFreeDriverLaw T:Measure P).map (fun f ↦ f+(2*T*v) • unitIntervalTime) := by
  unfold crossoverCholeskyDiagonalFreePathLaw
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext f
  change (2:ℝ) • ((1/2:ℝ) • f+(T*v) • unitIntervalTime)=_
  rw [smul_add,smul_smul,smul_smul]
  norm_num
  ring_nf

private theorem crossoverConv_path_translation (μ ν : Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (d e : P) :
    (μ.map (fun x ↦ x+d)).conv (ν.map (fun x ↦ x+e))=(μ.conv ν).map (fun x ↦ x+(d+e)) := by
  have hd : Measurable (fun x : P ↦ x+d) := measurable_id.add_const _
  have he : Measurable (fun x : P ↦ x+e) := measurable_id.add_const _
  have hde : Measurable (fun x : P ↦ x+(d+e)) := measurable_id.add_const _
  have hS : Measurable (fun z : P×P ↦ z.1+z.2) := measurable_fst.add measurable_snd
  rw [Measure.conv,Measure.conv,Measure.map_prod_map μ ν hd he,Measure.map_map hS (hd.prodMap he),
    Measure.map_map hde hS]
  congr 1
  funext z
  change (z.1+d)+(z.2+e)=z.1+z.2+(d+e)
  abel

set_option maxHeartbeats 8500000 in
theorem map_crossoverFreeCholeskyRankStep_logDetPath {T : ℝ} (hT : 0<T) (k : ℕ)
    (v : ℝ) (μ : ProbabilityMeasure X[k]) :
    ((crossoverFreeCholeskyRankStep k hT v μ:Measure X[k+1]).map (crossoverCholeskyLogDetPath (k+1)))=
      (((μ:Measure X[k]).map (crossoverCholeskyLogDetPath k)).conv
        ((crossoverCholeskyDiagonalFreePathLaw T v:Measure P).map (fun f ↦ (2:ℝ) • f))) := by
  let K := crossoverCholeskyDiagonalFreePathLaw T v
  let S := crossoverCholeskyLogDetPath k
  let A := crossoverCholeskyLogDetPath (k+1)
  let R (f : P) := (2:ℝ) • f
  let E (z : P×P) := z.1+z.2
  have hS := (continuous_crossoverCholeskyLogDetPath k).measurable
  have hA := (continuous_crossoverCholeskyLogDetPath (k+1)).measurable
  have hR : Measurable R := by unfold R; fun_prop
  have hE : Measurable E := measurable_fst.add measurable_snd
  change ((crossoverFreeCholeskyRankStep k hT v μ:Measure X[k+1]).map A)=
    Measure.map E (((μ:Measure X[k]).map S).prod ((K:Measure P).map R))
  rw [Measure.map_prod_map _ _ hS hR,Measure.map_map hE (hS.prodMap hR)]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hA]
  erw [lintegral_crossoverFreeCholeskyRankStep k hT v μ (f ∘ A) (hf.comp hA),
    lintegral_map hf (hE.comp (hS.prodMap hR)),← ProbabilityMeasure.toMeasure_prod]
  apply lintegral_congr
  intro x
  have h (z : V[k]) : f (A (crossoverQuadraticStateExtend k (x,z)))=f (S x.1+R x.2) :=
    congrArg f (crossoverCholeskyLogDetPath_extend (x,z))
  simp_rw [Function.comp_apply,h,lintegral_const,measure_univ,mul_one]
  rfl

theorem map_crossoverFreeCholeskyState_logDetPath {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    ((crossoverFreeCholeskyState hT v k:Measure X[k+1]).map (crossoverCholeskyLogDetPath (k+1)))=
      (crossoverBrownianFreeDriverLaw (((k+1:ℕ):ℝ)*T):Measure P).map
        (fun f ↦ f+(2*T*(∑ i : Fin (k+1),v i.val)) • unitIntervalTime) := by
  induction k with
  | zero =>
    unfold crossoverFreeCholeskyState
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_crossoverCholeskyLogDetPath 1).measurable
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable]
    have h : crossoverCholeskyLogDetPath 1 ∘
        (fun f : P ↦ (crossoverRankOneLogVector f,crossoverRankOnePositivePath f))=
        fun f : P ↦ (2:ℝ) • f := by
      funext f
      apply ContinuousMap.ext
      intro t
      exact congrArg (fun x : ℝ ↦ 2*x) (Fin.sum_univ_one (fun i : Fin 1 ↦ crossoverRankOneLogVector f t i))
    rw [h,map_crossoverCholeskyDiagonalFreePathLaw_double]
    norm_num [Fin.sum_univ_one]
  | succ k ih =>
    unfold crossoverFreeCholeskyState
    rw [map_crossoverFreeCholeskyRankStep_logDetPath,ih,map_crossoverCholeskyDiagonalFreePathLaw_double,
      crossoverConv_path_translation,conv_crossoverBrownianFreeDriverLaw (by positivity) hT.le]
    have hT' : ((k+1:ℕ):ℝ)*T+T=((k+1+1:ℕ):ℝ)*T := by push_cast; ring
    rw [hT']
    congr 1
    funext f
    rw [← add_smul,Fin.sum_univ_castSucc (fun i : Fin (k+1+1) ↦ v i.val)]
    congr 2
    simp only [Fin.val_castSucc,Fin.val_last]
    ring

theorem map_crossoverFreeWeylCholeskyState_logDetPath {T : ℝ} (hT : 0<T) (k : ℕ) :
    ((crossoverFreeWeylCholeskyState hT k:Measure X[k+1]).map (crossoverCholeskyLogDetPath (k+1)))=
      (crossoverBrownianFreeDriverLaw (((k+1:ℕ):ℝ)*T):Measure P) := by
  rw [crossoverFreeWeylCholeskyState,map_crossoverFreeCholeskyState_logDetPath]
  have h := sum_crossoverFreeWeylDrifts k
  simp only [h,mul_zero,zero_smul,add_zero,Measure.map_id']

end NHBandPoisson
