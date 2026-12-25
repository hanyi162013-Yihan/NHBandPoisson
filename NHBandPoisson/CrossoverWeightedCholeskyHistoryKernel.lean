module

public import NHBandPoisson.CrossoverFreeCholeskyHistoryKernel
public import NHBandPoisson.CrossoverWeightedCholeskyRowKernel

/-! The conditional cyclic law is built by successively pinning each
Gaussian shear row and multiplying by its relative return density. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverWeightedCholeskyHistoryKernel {T : ℝ} (hT : 0<T) :
    (k : ℕ)→Kernel H[k+1] X[k+1]
  | 0 => crossoverFreeCholeskyHistoryKernel hT 0
  | k+1 => crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT ∘ₖ
      (((crossoverWeightedCholeskyHistoryKernel hT k).comap
        (fun p i ↦ p i.castSucc) (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)) ×ₖ
        Kernel.deterministic (fun p ↦ p (Fin.last (k+1))) (measurable_pi_apply (Fin.last (k+1))))

instance crossoverWeightedCholeskyHistoryKernel_isSFiniteKernel {T : ℝ} (hT : 0<T) (k : ℕ) :
    IsSFiniteKernel (crossoverWeightedCholeskyHistoryKernel hT k) := by
  induction k with
  | zero => unfold crossoverWeightedCholeskyHistoryKernel; infer_instance
  | succ k ih =>
    let _ := ih
    unfold crossoverWeightedCholeskyHistoryKernel
    infer_instance

theorem crossoverWeightedCholeskyHistoryKernel_succ {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+2]) :
    crossoverWeightedCholeskyHistoryKernel hT (k+1) p=
      ((crossoverWeightedCholeskyHistoryKernel hT k (fun i ↦ p i.castSucc)).prod
        (Measure.dirac (p (Fin.last (k+1))))).bind (crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT) := by
  conv_lhs => rw [crossoverWeightedCholeskyHistoryKernel]
  rw [Kernel.comp_apply,Kernel.prod_apply,Kernel.comap_apply,Kernel.deterministic_apply]

theorem crossoverWeightedCholeskyHistoryKernel_commonScale {T : ℝ} (hT : 0<T) (k : ℕ)
    (p : H[k+1]) (s : P) :
    crossoverWeightedCholeskyHistoryKernel hT k (fun i ↦ s+p i)=
      (crossoverWeightedCholeskyHistoryKernel hT k p).map (crossoverCholeskyPathScale s) := by
  induction k with
  | zero => exact crossoverFreeCholeskyHistoryKernel_commonScale hT 0 p s
  | succ k ih =>
    let μ := crossoverWeightedCholeskyHistoryKernel hT k (fun i ↦ p i.castSucc)
    let v := p (Fin.last (k+1))
    let A := crossoverCholeskyPathScale (k:=k+1) s
    let B := crossoverCholeskyPathScale (k:=k+2) s
    let K := crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT
    let D (q : P) := s+q
    have hA : Measurable A := (continuous_crossoverCholeskyPathScale s).measurable
    have hB : Measurable B := (continuous_crossoverCholeskyPathScale s).measurable
    have hD : Measurable D := measurable_const.add measurable_id
    have Kmap : (K ∘ Prod.map A D)=(fun x : X[k+1]×P ↦ (K x).map B) := by
      funext x
      exact crossoverWeightedCholeskyRowKernel_commonScale (Nat.succ_pos k) hT s x.2 x.1
    rw [crossoverWeightedCholeskyHistoryKernel_succ,crossoverWeightedCholeskyHistoryKernel_succ,ih]
    change ((μ.map A).prod (Measure.dirac (D v))).bind K=
      ((μ.prod (Measure.dirac v)).bind K).map B
    rw [← Measure.map_dirac' hD,Measure.map_prod_map μ (Measure.dirac v) hA hD,
      Measure.bind_map (hA.prodMap hD).aemeasurable K.measurable.aemeasurable]
    change (μ.prod (Measure.dirac v)).bind (K ∘ Prod.map A D)=_
    rw [Kmap,Measure.map_bind K.measurable.aemeasurable hB.aemeasurable]

end NHBandPoisson
