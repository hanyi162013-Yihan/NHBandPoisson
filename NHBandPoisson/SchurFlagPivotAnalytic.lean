module

public import NHBandPoisson.SchurFlagRowPivot
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The row pivot solve depends holomorphically on the flag wherever each
selected minor is invertible. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype R] {k : ℕ}

private theorem analyticAt_det_of_entries {d : Type*} [Fintype d] [DecidableEq d]
    {M : E → Matrix d d ℂ} {x : E} (h : ∀ i j, AnalyticAt ℂ (fun y ↦ M y i j) x) :
    AnalyticAt ℂ (fun y ↦ (M y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ ↦ h (σ i) i))

private theorem analyticAt_matrix_inv_apply_of_entries {d : Type*} [Fintype d] [DecidableEq d]
    {M : E → Matrix d d ℂ} {x : E} (h : ∀ i j, AnalyticAt ℂ (fun y ↦ M y i j) x)
    (hx : (M x).det ≠ 0) (i j : d) :
    AnalyticAt ℂ (fun y ↦ (M y)⁻¹ i j) x := by
  have hDet := analyticAt_det_of_entries h
  have hAdj : AnalyticAt ℂ (fun y ↦ (M y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply analyticAt_det_of_entries
    intro a b
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact analyticAt_const
    · simpa only [Matrix.updateRow_ne ha] using h a b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact hAdj.div hDet hx

theorem analyticAt_schurFlagSolvePivots_family
    (q : R → Fin k ↪ R) (V : E → Matrix R (Fin k) ℂ)
    (A : E → Matrix (Fin k) (Fin k) ℂ) (F : E → Matrix R R ℂ)
    {x : E} (hV : ∀ i j, AnalyticAt ℂ (fun y ↦ V y i j) x)
    (hA : ∀ i j, AnalyticAt ℂ (fun y ↦ A y i j) x)
    (hF : ∀ i j, AnalyticAt ℂ (fun y ↦ F y i j) x)
    (hx : ∀ r, (schurFlagRowPivotBlock q (V x) r).det ≠ 0) :
    AnalyticAt ℂ (fun y ↦ schurFlagSolvePivots q (V y) (A y) (F y)) x := by
  refine AnalyticAt.pi (fun r ↦ AnalyticAt.pi (fun i ↦ ?_))
  simp only [schurFlagSolvePivots, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (analyticAt_matrix_inv_apply_of_entries (fun a b ↦ hV (q r b) a) (hx r) i j).mul
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  exact (Finset.analyticAt_fun_sum _ (fun l _ ↦ (hV r l).mul (hA l j))).sub
    (Finset.analyticAt_fun_sum _ (fun l _ ↦ (hF r l).mul (hV l j)))

theorem analyticAt_schurFlagSolvePivots
    (q : R → Fin k ↪ R) (V : E → Matrix R (Fin k) ℂ)
    (A : E → Matrix (Fin k) (Fin k) ℂ) (F : Matrix R R ℂ)
    {x : E} (hV : ∀ i j, AnalyticAt ℂ (fun y ↦ V y i j) x)
    (hA : ∀ i j, AnalyticAt ℂ (fun y ↦ A y i j) x)
    (hx : ∀ r, (schurFlagRowPivotBlock q (V x) r).det ≠ 0) :
    AnalyticAt ℂ (fun y ↦ schurFlagSolvePivots q (V y) (A y) F) x :=
  analyticAt_schurFlagSolvePivots_family q V A (fun _ ↦ F) hV hA
    (fun _ _ ↦ analyticAt_const) hx

end NHBandPoisson
