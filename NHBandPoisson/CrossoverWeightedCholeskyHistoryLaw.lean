module

public import NHBandPoisson.CrossoverFreeCholeskyHistoryLaw
public import NHBandPoisson.CrossoverWeightedCholeskyHistoryKernel
public import NHBandPoisson.CrossoverWeightedCholeskyLimit

/-! The weighted cyclic law can equivalently sample all diagonal
bridges before the pinned shear rows and their return factors. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

theorem crossoverWeightedCholeskyState_eq_historyKernel {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverWeightedCholeskyState hT k=
      crossoverWeightedCholeskyHistoryKernel hT k ∘ₘ
        Measure.pi (fun _ : Fin (k+1) ↦ (crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  let ν := crossoverCholeskyDiagonalBridgeLaw T
  induction k with
  | zero =>
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    have hF : Measurable F := (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    have h0 : (Measure.pi (fun _ : Fin 1 ↦ (ν:Measure P))).map (Function.eval 0)=(ν:Measure P) :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ (ν:Measure P)) 0).map_eq
    unfold crossoverWeightedCholeskyState crossoverWeightedCholeskyHistoryKernel crossoverFreeCholeskyHistoryKernel
    rw [Measure.deterministic_comp_eq_map]
    change Measure.map F (ν:Measure P)=
      Measure.map (F ∘ Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ (ν:Measure P))
    rw [← Measure.map_map hF (measurable_pi_apply 0),h0]
  | succ k ih =>
    let κ := crossoverWeightedCholeskyHistoryKernel hT k
    let K := crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT
    let J (p : H[k+2]) := ((fun i : Fin (k+1) ↦ p i.castSucc),p (Fin.last (k+1)))
    have hJ : Measurable J := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last (k+1)))
    let π := Measure.pi (fun _ : Fin (k+2) ↦ (ν:Measure P))
    have hκ : (crossoverWeightedCholeskyHistoryKernel hT (k+1):H[k+2]→Measure X[k+2])=
        (K ∘ₖ (κ ∥ₖ Kernel.id)) ∘ J := by
      funext p
      rw [crossoverWeightedCholeskyHistoryKernel_succ,Function.comp_apply,Kernel.comp_apply,
        Kernel.parallelComp_apply,Kernel.id_apply]
    unfold crossoverWeightedCholeskyState
    rw [ih]
    change K ∘ₘ ((κ ∘ₘ Measure.pi (fun _ : Fin (k+1) ↦ (ν:Measure P))).prod (ν:Measure P))=
      π.bind (crossoverWeightedCholeskyHistoryKernel hT (k+1))
    rw [hκ]
    change _=π.bind (fun h ↦ (K ∘ₖ (κ ∥ₖ Kernel.id)) (J h))
    rw [← Measure.bind_map hJ.aemeasurable (Kernel.measurable _).aemeasurable,
      show π.map J=(Measure.pi (fun _ : Fin (k+1) ↦ (ν:Measure P))).prod (ν:Measure P) from
        map_crossoverCholeskyHistorySplit (fun _ ↦ ν),Measure.prod_comp_left,Measure.comp_assoc]

end NHBandPoisson
