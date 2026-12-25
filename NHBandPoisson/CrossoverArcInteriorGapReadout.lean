module

public import NHBandPoisson.CrossoverArcCutHeatIntegral

/-! Reading the first two times adds one gap to each interior sum. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

local notation "Y[" n "]" => (Fin (2*n+1)→ℝ)

theorem crossoverArcCyclicInteriorGapA_zero (t : Y[0]) :
    crossoverArcCyclicInteriorGapA 0 t=0 := by
  simp [crossoverArcCyclicInteriorGapA]

theorem crossoverArcCyclicInteriorGapB_zero (t : Y[0]) :
    crossoverArcCyclicInteriorGapB 0 t=0 := by
  have h : Fin.last (2*0)=0 := Fin.ext rfl
  rw [crossoverArcCyclicInteriorGapB,crossoverArcCyclicInteriorGapA_zero,h,sub_self,sub_zero]

theorem crossoverArcCyclicInteriorGapA_cons_cons (n : ℕ) (x y : ℝ) (t : Y[n]) :
    crossoverArcCyclicInteriorGapA (n+1) (Fin.cons x (Fin.cons y t))=
      (y-x)+crossoverArcCyclicInteriorGapA n t := by
  have hSecondHead : crossoverArcInteriorSecondIndex (n+1) 0=(0:Fin (2*n+2)).succ :=
    Fin.ext rfl
  have hFirstHead : crossoverArcInteriorMarkIndex (n+1) (0:Fin (n+1)).castSucc=0 :=
    Fin.ext rfl
  have hSecond (i : Fin n) : crossoverArcInteriorSecondIndex (n+1) i.succ=
      (crossoverArcInteriorSecondIndex n i).succ.succ := Fin.ext rfl
  have hFirst (i : Fin n) : crossoverArcInteriorMarkIndex (n+1) (i.succ.castSucc)=
      (crossoverArcInteriorMarkIndex n i.castSucc).succ.succ := Fin.ext rfl
  unfold crossoverArcCyclicInteriorGapA
  rw [Fin.sum_univ_succ]
  simp only [hSecondHead,hFirstHead,hSecond,hFirst,Fin.cons_succ,Fin.cons_zero]

theorem crossoverArcCyclicInteriorGapB_cons_cons (n : ℕ) (x y : ℝ) (t : Y[n]) :
    crossoverArcCyclicInteriorGapB (n+1) (Fin.cons x (Fin.cons y t))=
      (t 0-y)+crossoverArcCyclicInteriorGapB n t := by
  have hLast : Fin.last (2*(n+1))=(Fin.last (2*n)).succ.succ := Fin.ext rfl
  unfold crossoverArcCyclicInteriorGapB
  rw [crossoverArcCyclicInteriorGapA_cons_cons,hLast]
  simp only [Fin.cons_succ,Fin.cons_zero]
  ring

theorem continuous_crossoverArc_cons_left {n : ℕ} (x : ℝ) :
    Continuous (fun t : (Fin n→ℝ) ↦ Fin.cons (α:=fun _ ↦ ℝ) x t) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using
      (continuous_const : Continuous (fun _ : (Fin n→ℝ) ↦ x))
  | succ i => simpa only [Fin.cons_succ] using (continuous_apply i)

end NHBandPoisson
