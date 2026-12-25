module

public import NHBandPoisson.JointConstraintChartRaw
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The explicit simultaneous-eigenline chart is differentiable in
the free matrix entries and both line coordinates. -/

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

abbrev JointPathChartParameter (n : ℕ) :=
  (Fin (n+1) → ℂ) × (Fin (n+1) → ℂ) × Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def jointPathChartNonzeroDomain (n : ℕ) : Set (JointPathChartParameter n) :=
  {p | (∀ i, p.1 i≠0) ∧ (∀ i, p.2.1 i≠0)}

theorem isOpen_jointPathChartNonzeroDomain (n : ℕ) : IsOpen (jointPathChartNonzeroDomain n) := by
  have h : jointPathChartNonzeroDomain n=
      {p : JointPathChartParameter n | (∏ i, p.1 i*p.2.1 i)≠0} := by
    ext p
    simp only [jointPathChartNonzeroDomain,Set.mem_ofPred_eq,Finset.prod_ne_zero_iff,Finset.mem_univ,
      forall_true_left,mul_ne_zero_iff,forall_and]
  rw [h]
  have hContinuous : Continuous (fun p : JointPathChartParameter n ↦ ∏ i, p.1 i*p.2.1 i) := by fun_prop
  exact isOpen_ne_fun hContinuous continuous_const

theorem differentiableAt_jointPathConstraintChartRaw {p : JointPathChartParameter n}
    (hp : p∈jointPathChartNonzeroDomain n) :
    DifferentiableAt ℂ (fun x : JointPathChartParameter n ↦ jointPathConstraintChartRaw x.1 x.2.1 x.2.2) p := by
  let B (x : JointPathChartParameter n) :=
    jointPathResidualWeights x.1 x.2.1 (-(jointPathReducedAction x.1 x.2.1 x.2.2))
  let C (x : JointPathChartParameter n) := jointPathPivotIncidenceEquiv.symm (B x)
  let U (x : JointPathChartParameter n) := jointPathEntryUnscale x.1 x.2.1 (C x)
  have hB : DifferentiableAt ℂ B p := by
    apply DifferentiableAt.prodMk
    · refine differentiableAt_pi.mpr (fun i ↦ ?_)
      simp only [B,jointPathResidualWeights,jointPathReducedAction,Prod.fst_neg,Pi.neg_apply,
        Matrix.mulVec,dotProduct]
      fun_prop
    · refine differentiableAt_pi.mpr (fun i ↦ ?_)
      simp only [B,jointPathResidualWeights,jointPathReducedAction,Prod.snd_neg,Pi.neg_apply,
        Matrix.vecMul,dotProduct,Function.comp_apply]
      fun_prop
  have hC : DifferentiableAt ℂ C p :=
    ((LinearMap.toContinuousLinearMap ((jointPathPivotIncidenceEquiv (K := ℂ) (n := n)).symm.toLinearMap)).differentiableAt).comp p hB
  have hU₁ (i : Fin (n+1)) : DifferentiableAt ℂ (fun x ↦ (U x).1 i) p := by
    have hi : DifferentiableAt ℂ (fun x : JointPathChartParameter n ↦ x.1 i*x.2.1 i) p := by fun_prop
    have hInv := hi.inv (mul_ne_zero (hp.1 i) (hp.2 i))
    have hEval : DifferentiableAt ℂ (fun x ↦ (C x).1 i) p := differentiableAt_pi.mp hC.fst i
    exact hInv.mul hEval
  have hU₂ (i : Fin n) : DifferentiableAt ℂ (fun x ↦ (U x).2 i) p := by
    have hi : DifferentiableAt ℂ (fun x : JointPathChartParameter n ↦ x.1 i.castSucc*x.2.1 i.succ) p := by
      fun_prop
    have hInv := hi.inv (mul_ne_zero (hp.1 i.castSucc) (hp.2 i.succ))
    have hEval : DifferentiableAt ℂ (fun x ↦ (C x).2 i) p := differentiableAt_pi.mp hC.snd i
    exact hInv.mul hEval
  have hPivot : DifferentiableAt ℂ (fun x ↦ jointPathPivotMatrix (U x)) p := by
    change DifferentiableAt ℂ (fun x i j ↦ jointPathPivotMatrix (U x) i j) p
    refine differentiableAt_pi.mpr (fun i ↦ differentiableAt_pi.mpr (fun j ↦ ?_))
    by_cases hij : i=j
    · simp only [jointPathPivotMatrix,Matrix.of_apply,hij,ite_true]
      exact hU₁ j
    · by_cases h : i.val+1=j.val
      · simp only [jointPathPivotMatrix,Matrix.of_apply,hij,ite_false,dite_eq_left h]
        exact hU₂ ⟨i.val,by have := j.isLt; omega⟩
      · simp only [jointPathPivotMatrix,Matrix.of_apply,hij,h,ite_false,dite_false]
        exact differentiableAt_const _
  have hH : DifferentiableAt ℂ (fun x : JointPathChartParameter n ↦ x.2.2) p := by fun_prop
  exact hH.add hPivot

end NHBandPoisson
