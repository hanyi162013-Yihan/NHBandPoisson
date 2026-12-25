module

public import NHBandPoisson.CrossoverFreeCholeskyRowKernel

/-! Conditional on all log diagonal paths, the free triangular
construction is a succession of the same Markov row kernels. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverFreeCholeskyHistoryKernel {T : ℝ} (hT : 0<T) :
    (k : ℕ)→Kernel H[k+1] X[k+1]
  | 0 => Kernel.deterministic
      (fun p ↦ (crossoverRankOneLogVector (p 0),crossoverRankOnePositivePath (p 0)))
      ((continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable.comp
        (measurable_pi_apply 0))
  | k+1 => crossoverFreeCholeskyRowKernel (k+1) hT ∘ₖ
      (((crossoverFreeCholeskyHistoryKernel hT k).comap
        (fun p i ↦ p i.castSucc) (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)) ×ₖ
        Kernel.deterministic (fun p ↦ p (Fin.last (k+1))) (measurable_pi_apply (Fin.last (k+1))))

instance crossoverFreeCholeskyHistoryKernel_isMarkovKernel {T : ℝ} (hT : 0<T) (k : ℕ) :
    IsMarkovKernel (crossoverFreeCholeskyHistoryKernel hT k) := by
  induction k with
  | zero => unfold crossoverFreeCholeskyHistoryKernel; infer_instance
  | succ k ih =>
    let _ := ih
    unfold crossoverFreeCholeskyHistoryKernel
    infer_instance

theorem crossoverFreeCholeskyHistoryKernel_succ {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+2]) :
    crossoverFreeCholeskyHistoryKernel hT (k+1) p=
      ((crossoverFreeCholeskyHistoryKernel hT k (fun i ↦ p i.castSucc)).prod
        (Measure.dirac (p (Fin.last (k+1))))).bind (crossoverFreeCholeskyRowKernel (k+1) hT) := by
  conv_lhs => rw [crossoverFreeCholeskyHistoryKernel]
  rw [Kernel.comp_apply,Kernel.prod_apply,Kernel.comap_apply,Kernel.deterministic_apply]

theorem crossoverFreeCholeskyRowKernel_commonScale {k : ℕ} {T : ℝ} (hT : 0<T)
    (s v : P) (x : X[k]) :
    crossoverFreeCholeskyRowKernel k hT (crossoverCholeskyPathScale s x,s+v)=
      (crossoverFreeCholeskyRowKernel k hT (x,v)).map (crossoverCholeskyPathScale s) := by
  rw [crossoverFreeCholeskyRowKernel_apply,crossoverFreeCholeskyRowKernel_apply,
    crossoverFreeCholeskyShearFiber_commonScale]
  have h := congrArg (fun m : ProbabilityMeasure X[k+1] ↦ (m:Measure X[k+1]))
    (map_crossoverQuadraticStateExtend_commonScale s v x (crossoverFreeCholeskyShearFiber k hT (x,v)))
  simpa only [ProbabilityMeasure.toMeasure_map] using h

theorem crossoverFreeCholeskyHistoryKernel_commonScale {T : ℝ} (hT : 0<T) (k : ℕ)
    (p : H[k+1]) (s : P) :
    crossoverFreeCholeskyHistoryKernel hT k (fun i ↦ s+p i)=
      (crossoverFreeCholeskyHistoryKernel hT k p).map (crossoverCholeskyPathScale s) := by
  induction k with
  | zero =>
    simp only [crossoverFreeCholeskyHistoryKernel,Kernel.deterministic_apply]
    rw [Measure.map_dirac' (continuous_crossoverCholeskyPathScale s).measurable]
    congr 1
    apply Prod.ext
    · apply ContinuousMap.ext
      intro t
      rfl
    · apply ContinuousMap.ext
      intro t
      funext i j
      change (Real.exp (s t+p 0 t):ℂ)=(Real.exp (s t):ℂ)*(Real.exp (p 0 t):ℂ)
      rw [Real.exp_add,Complex.ofReal_mul]
  | succ k ih =>
    let μ := crossoverFreeCholeskyHistoryKernel hT k (fun i ↦ p i.castSucc)
    let v := p (Fin.last (k+1))
    let A := crossoverCholeskyPathScale (k:=k+1) s
    let B := crossoverCholeskyPathScale (k:=k+2) s
    let K := crossoverFreeCholeskyRowKernel (k+1) hT
    let D (q : P) := s+q
    have hA : Measurable A := (continuous_crossoverCholeskyPathScale s).measurable
    have hB : Measurable B := (continuous_crossoverCholeskyPathScale s).measurable
    have hD : Measurable D := measurable_const.add measurable_id
    have Kmap : (K ∘ Prod.map A D)=(fun x : X[k+1]×P ↦ (K x).map B) := by
      funext x
      exact crossoverFreeCholeskyRowKernel_commonScale hT s x.2 x.1
    rw [crossoverFreeCholeskyHistoryKernel_succ,crossoverFreeCholeskyHistoryKernel_succ,ih]
    change ((μ.map A).prod (Measure.dirac (D v))).bind K=
      ((μ.prod (Measure.dirac v)).bind K).map B
    rw [← Measure.map_dirac' hD,Measure.map_prod_map μ (Measure.dirac v) hA hD,
      Measure.bind_map (hA.prodMap hD).aemeasurable K.measurable.aemeasurable]
    change (μ.prod (Measure.dirac v)).bind (K ∘ Prod.map A D)=_
    rw [Kmap,Measure.map_bind K.measurable.aemeasurable hB.aemeasurable]

end NHBandPoisson
