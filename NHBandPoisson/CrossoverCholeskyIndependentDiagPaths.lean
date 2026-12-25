module

public import NHBandPoisson.CrossoverCholeskyDiagonalPathMarginal

/-! The coordinate histories of the free log diagonal path have the
product law of the original drifted Brownian drivers. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "D[" k "]" => C(unitInterval,Fin k→ℝ)
local notation "B" => C(unitInterval,ℝ)

def crossoverCholeskyLogHistories (k : ℕ) (x : D[k]) (i : Fin k) : B :=
  ⟨fun t ↦ x t i,(continuous_apply i).comp x.continuous⟩

theorem continuous_crossoverCholeskyLogHistories (k : ℕ) :
    Continuous (crossoverCholeskyLogHistories k) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_apply i).comp (continuous_fst.eval continuous_snd)

theorem crossoverCholeskyLogHistories_append {k : ℕ} (x : D[k]) (b : B) :
    crossoverCholeskyLogHistories (k+1) (crossoverAppendLogPath k (x,b))=
      Fin.snoc (α:=fun _ ↦ B) (crossoverCholeskyLogHistories k x) b := by
  funext i
  apply ContinuousMap.ext
  intro t
  induction i using Fin.lastCases with
  | last => simp [crossoverCholeskyLogHistories,crossoverAppendLogPath]
  | cast j => simp [crossoverCholeskyLogHistories,crossoverAppendLogPath]

theorem map_crossoverFreeCholeskyDiagonalPathMarginal_histories (T : ℝ) (v : ℕ→ℝ) (k : ℕ) :
    (crossoverFreeCholeskyDiagonalPathMarginal T v k).map (crossoverCholeskyLogHistories (k+1))=
      ProbabilityMeasure.pi (fun i : Fin (k+1) ↦ crossoverCholeskyDiagonalFreePathLaw T (v i.val)) := by
  induction k with
  | zero =>
    let ν := (crossoverCholeskyDiagonalFreePathLaw T (v 0):Measure B)
    let e := MeasurableEquiv.funUnique (Fin 1) B
    have h := (measurePreserving_funUnique ν (Fin 1)).symm e
    apply ProbabilityMeasure.toMeasure_injective
    simp only [crossoverFreeCholeskyDiagonalPathMarginal,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi]
    rw [Measure.map_map (continuous_crossoverCholeskyLogHistories 1).measurable
      continuous_crossoverRankOneLogVector.measurable]
    change Measure.map _ ν=_
    have hF : crossoverCholeskyLogHistories 1 ∘ crossoverRankOneLogVector=(e.symm:B→Fin 1→B) := by
      funext f i
      apply ContinuousMap.ext
      intro t
      rfl
    rw [hF,h.map_eq]
    apply congrArg Measure.pi
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    rw [hi]
    rfl
  | succ k ih =>
    let H := crossoverCholeskyLogHistories (k+1)
    let A := crossoverFreeCholeskyDiagonalPathMarginal T v k
    let ν (i : ℕ) := crossoverCholeskyDiagonalFreePathLaw T (v i)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) ↦ B) (Fin.last (k+1))
    let J (p : D[k+1]×B) := (p.2,H p.1)
    have hJ : Measurable J := measurable_snd.prodMk ((continuous_crossoverCholeskyLogHistories _).measurable.comp measurable_fst)
    have hEq : crossoverCholeskyLogHistories (k+2) ∘ crossoverAppendLogPath (k+1)=e.symm ∘ J := by
      funext p
      rw [Function.comp_apply,Function.comp_apply,crossoverCholeskyLogHistories_append]
      simp [e,J,H,MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    have hPi := ((measurePreserving_piFinSuccAbove
      (fun i : Fin (k+2) ↦ (ν i.val:Measure B)) (Fin.last (k+1))).symm e).map_eq
    have hI := congrArg (fun p : ProbabilityMeasure (Fin (k+1)→B) ↦ (p:Measure (Fin (k+1)→B))) ih
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi] at hI
    apply ProbabilityMeasure.toMeasure_injective
    simp only [crossoverFreeCholeskyDiagonalPathMarginal,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_pi]
    rw [Measure.map_map (continuous_crossoverCholeskyLogHistories _).measurable
      (continuous_crossoverAppendLogPath _).measurable,hEq,← Measure.map_map e.symm.measurable hJ]
    change Measure.map (e.symm : B×(Fin (k+1)→B)→Fin (k+2)→B)
      (Measure.map J ((A:Measure D[k+1]).prod (ν (k+1):Measure B)))=_
    have hSwap : J=Prod.swap ∘ Prod.map H id := rfl
    have hH : Measurable H := (continuous_crossoverCholeskyLogHistories _).measurable
    rw [hSwap,← Measure.map_map measurable_swap (hH.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hH measurable_id,Measure.map_id]
    change Measure.map (e.symm : B×(Fin (k+1)→B)→Fin (k+2)→B)
      (Measure.map Prod.swap (((A:Measure D[k+1]).map H).prod (ν (k+1):Measure B)))=_
    rw [Measure.measurePreserving_swap.map_eq,hI]
    simpa only [Fin.succAbove_last,Fin.val_castSucc,Fin.val_last] using hPi

theorem map_crossoverFreeCholeskyState_logHistories {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    ((crossoverFreeCholeskyState hT v k).map Prod.fst).map (crossoverCholeskyLogHistories (k+1))=
      ProbabilityMeasure.pi (fun i : Fin (k+1) ↦ crossoverCholeskyDiagonalFreePathLaw T (v i.val)) := by
  rw [map_crossoverFreeCholeskyState_logPaths,map_crossoverFreeCholeskyDiagonalPathMarginal_histories]

end NHBandPoisson
