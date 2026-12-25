module

public import NHBandPoisson.CrossoverCholeskyRowScale
public import NHBandPoisson.CrossoverCholeskyUnitDeterminant

/-! The determinant-one state is invariant under common scaling.
Consequently the pinned row law projected onto these states is
independent of a common shift of the input diagonal paths. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

theorem continuous_crossoverCholeskyPathScale_joint (k : ℕ) :
    Continuous (fun p : P×X[k] ↦ crossoverCholeskyPathScale p.1 p.2) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    change Continuous (fun p : (P×X[k])×unitInterval ↦ p.1.1 p.2+p.1.2.1 p.2 i)
    exact (continuous_fst.fst.eval continuous_snd).add ((continuous_apply i).comp
      (continuous_fst.snd.fst.eval continuous_snd))
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (P×X[k])×unitInterval ↦ (Real.exp (p.1.1 p.2):ℂ) • p.1.2.2 p.2)
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_fst.fst.eval continuous_snd))).smul (continuous_fst.snd.snd.eval continuous_snd)

theorem continuous_crossoverCholeskyDeterminantOneState (k : ℕ) :
    Continuous (crossoverCholeskyDeterminantOneState k) := by
  have h : Continuous (crossoverCholeskyMeanLogPath k) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp
      (continuous_fst.fst.eval continuous_snd)).div_const _
  exact (continuous_crossoverCholeskyPathScale_joint k).comp (h.neg.prodMk continuous_id)

theorem crossoverCholeskyPathScale_add {k : ℕ} (s r : P) (x : X[k]) :
    crossoverCholeskyPathScale s (crossoverCholeskyPathScale r x)=
      crossoverCholeskyPathScale (s+r) x := by
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    funext i
    change s t+(r t+x.1 t i)=(s t+r t)+x.1 t i
    rw [add_assoc]
  · apply ContinuousMap.ext
    intro t
    change (Real.exp (s t):ℂ) • ((Real.exp (r t):ℂ) • x.2 t)=
      (Real.exp (s t+r t):ℂ) • x.2 t
    rw [smul_smul,Real.exp_add,Complex.ofReal_mul]

theorem crossoverCholeskyMeanLogPath_commonScale {k : ℕ} (hk : 0<k) (s : P) (x : X[k]) :
    crossoverCholeskyMeanLogPath k (crossoverCholeskyPathScale s x)=s+crossoverCholeskyMeanLogPath k x := by
  apply ContinuousMap.ext
  intro t
  change (∑ i,(s t+x.1 t i))/(k:ℝ)=s t+(∑ i,x.1 t i)/(k:ℝ)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (k:ℝ)≠0 := by positivity
  field_simp

theorem crossoverCholeskyDeterminantOneState_commonScale {k : ℕ} (hk : 0<k) (s : P) (x : X[k]) :
    crossoverCholeskyDeterminantOneState k (crossoverCholeskyPathScale s x)=
      crossoverCholeskyDeterminantOneState k x := by
  unfold crossoverCholeskyDeterminantOneState
  rw [crossoverCholeskyMeanLogPath_commonScale hk,crossoverCholeskyPathScale_add]
  rw [show -(s+crossoverCholeskyMeanLogPath k x)+s= -crossoverCholeskyMeanLogPath k x by abel]

theorem map_crossoverPinnedCholeskyRow_determinantOne_commonScale {k : ℕ} {T : ℝ} (hT : 0<T)
    (s v : P) (x : X[k]) :
    ((crossoverPathTerminalBridgeLaw
      (crossoverFreeCholeskyShearFiber k hT (crossoverCholeskyPathScale s x,s+v)) 0).map
      (fun z ↦ crossoverQuadraticStateExtend k ((crossoverCholeskyPathScale s x,s+v),z))).map
        (crossoverCholeskyDeterminantOneState (k+1))=
    ((crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT (x,v)) 0).map
      (fun z ↦ crossoverQuadraticStateExtend k ((x,v),z))).map (crossoverCholeskyDeterminantOneState (k+1)) := by
  rw [map_crossoverPinnedCholeskyRow_commonScale]
  let μ := (crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT (x,v)) 0).map
    (fun z ↦ crossoverQuadraticStateExtend k ((x,v),z))
  let A := crossoverCholeskyDeterminantOneState (k+1)
  let B := crossoverCholeskyPathScale (k:=k+1) s
  change (μ.map B).map A=μ.map A
  have hA : Measurable A := (continuous_crossoverCholeskyDeterminantOneState _).measurable
  have hB : Measurable B := (continuous_crossoverCholeskyPathScale s).measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hA hB]
  exact congrArg (Measure.map · (μ:Measure X[k+1])) (funext fun y ↦
    crossoverCholeskyDeterminantOneState_commonScale (Nat.succ_pos k) s y)

end NHBandPoisson
