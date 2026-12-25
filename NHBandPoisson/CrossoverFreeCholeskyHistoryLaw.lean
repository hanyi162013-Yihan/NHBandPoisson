module

public import NHBandPoisson.CrossoverFreeCholeskyHistoryKernel
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Sampling all independent log diagonal histories first, then
applying the conditional row kernels, gives the original free state law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

theorem map_crossoverCholeskyHistorySplit {k : ℕ} (ν : ℕ→ProbabilityMeasure P) :
    (Measure.pi (fun i : Fin (k+1) ↦ (ν i.val:Measure P))).map
      (fun p : H[k+1] ↦ ((fun i : Fin k ↦ p i.castSucc),p (Fin.last k)))=
      (Measure.pi (fun i : Fin k ↦ (ν i.val:Measure P))).prod (ν k:Measure P) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ P) (Fin.last k)
  have he : (fun p : H[k+1] ↦ ((fun i : Fin k ↦ p i.castSucc),p (Fin.last k)))=Prod.swap ∘ e := by
    funext p
    simp only [Function.comp_apply,Prod.swap,e,MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_last]
    rfl
  rw [he,← Measure.map_map measurable_swap e.measurable,
    (measurePreserving_piFinSuccAbove (fun i : Fin (k+1) ↦ (ν i.val:Measure P)) (Fin.last k)).map_eq]
  simp only [Fin.val_last,Fin.succAbove_last,Fin.val_castSucc,Measure.measurePreserving_swap.map_eq]

theorem crossoverFreeCholeskyState_eq_historyKernel {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    (crossoverFreeCholeskyState hT v k:Measure X[k+1])=
      crossoverFreeCholeskyHistoryKernel hT k ∘ₘ
        Measure.pi (fun i : Fin (k+1) ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P)) := by
  let ν (j : ℕ) := crossoverCholeskyDiagonalFreePathLaw T (v j)
  induction k with
  | zero =>
    unfold crossoverFreeCholeskyState crossoverFreeCholeskyHistoryKernel
    rw [ProbabilityMeasure.toMeasure_map,Measure.deterministic_comp_eq_map]
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    have hF : Measurable F := (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    have h0 : (Measure.pi (fun i : Fin 1 ↦ (ν i.val:Measure P))).map (Function.eval 0)=(ν 0:Measure P) :=
      (measurePreserving_eval (fun i : Fin 1 ↦ (ν i.val:Measure P)) 0).map_eq
    change Measure.map F (ν 0:Measure P)=
      Measure.map (F ∘ Function.eval 0) (Measure.pi fun i : Fin 1 ↦ (ν i.val:Measure P))
    rw [← Measure.map_map hF (measurable_pi_apply 0),h0]
  | succ k ih =>
    let κ := crossoverFreeCholeskyHistoryKernel hT k
    let K := crossoverFreeCholeskyRowKernel (k+1) hT
    let J (p : H[k+2]) := ((fun i : Fin (k+1) ↦ p i.castSucc),p (Fin.last (k+1)))
    have hJ : Measurable J := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last (k+1)))
    let π := Measure.pi (fun i : Fin (k+2) ↦ (ν i.val:Measure P))
    have hκ : (crossoverFreeCholeskyHistoryKernel hT (k+1):H[k+2]→Measure X[k+2])=
        (K ∘ₖ (κ ∥ₖ Kernel.id)) ∘ J := by
      funext p
      rw [crossoverFreeCholeskyHistoryKernel_succ,Function.comp_apply,Kernel.comp_apply,
        Kernel.parallelComp_apply,Kernel.id_apply]
    unfold crossoverFreeCholeskyState
    rw [crossoverFreeCholeskyRankStep_eq_rowKernel,ProbabilityMeasure.toMeasure_prod,ih]
    change K ∘ₘ ((κ ∘ₘ Measure.pi (fun i : Fin (k+1) ↦ (ν i.val:Measure P))).prod (ν (k+1):Measure P))=
      π.bind (crossoverFreeCholeskyHistoryKernel hT (k+1))
    rw [hκ]
    change _=π.bind (fun h ↦ (K ∘ₖ (κ ∥ₖ Kernel.id)) (J h))
    rw [← Measure.bind_map hJ.aemeasurable (Kernel.measurable _).aemeasurable,
      show π.map J=(Measure.pi (fun i : Fin (k+1) ↦ (ν i.val:Measure P))).prod (ν (k+1):Measure P) from
        map_crossoverCholeskyHistorySplit ν,Measure.prod_comp_left,Measure.comp_assoc]

end NHBandPoisson
