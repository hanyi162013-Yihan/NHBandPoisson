module

public import NHBandPoisson.CrossoverCholeskyCommonScale
public import NHBandPoisson.CrossoverFreeCholeskyLogDet

/-! Removing the mean log diagonal yields a determinant-one cone
path and preserves the marked conjugation used in the correlation limit. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)

def crossoverCholeskyMeanLogPath (k : ℕ) (x : X[k]) : B :=
  ⟨fun t ↦ (∑ i,x.1 t i)/(k:ℝ),
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp x.1.continuous).div_const _⟩

def crossoverCholeskyDeterminantOneState (k : ℕ) (x : X[k]) : X[k] :=
  crossoverCholeskyPathScale (-crossoverCholeskyMeanLogPath k x) x

theorem crossoverCholeskyLogDetEval_scale {k : ℕ} (s : B) (x : X[k]) (t : unitInterval) :
    crossoverCholeskyLogDetEval k t (crossoverCholeskyPathScale s x)=
      crossoverCholeskyLogDetEval k t x+2*(k:ℝ)*s t := by
  simp only [crossoverCholeskyLogDetEval,crossoverCholeskyPathScale,ContinuousMap.coe_mk,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem crossoverCholeskyLogDetEval_determinantOne {k : ℕ} (hk : 0<k) (x : X[k]) (t : unitInterval) :
    crossoverCholeskyLogDetEval k t (crossoverCholeskyDeterminantOneState k x)=0 := by
  rw [crossoverCholeskyDeterminantOneState,crossoverCholeskyLogDetEval_scale]
  change 2*(∑ i,x.1 t i)+2*(k:ℝ)*(-((∑ i,x.1 t i)/(k:ℝ)))=0
  have hn : (k:ℝ)≠0 := by positivity
  field_simp
  ring

theorem det_crossoverCholeskyDeterminantOneCone {k : ℕ} (hk : 0<k) (x : X[k]) (t : unitInterval) :
    (crossoverCholeskyConeReadout k (crossoverCholeskyDeterminantOneState k x) t).det=1 := by
  rw [det_crossoverCholeskyConeReadout]
  change (Real.exp (crossoverCholeskyLogDetEval k t (crossoverCholeskyDeterminantOneState k x)):ℂ)=1
  rw [crossoverCholeskyLogDetEval_determinantOne hk,Real.exp_zero,Complex.ofReal_one]

theorem crossoverCholeskyDeterminantOneCone_conjugation {k : ℕ} (x : X[k]) (t : unitInterval)
    (A : M[k]) :
    let F := crossoverCholeskyConeReadout k x t
    let G := crossoverCholeskyConeReadout k (crossoverCholeskyDeterminantOneState k x) t
    G*A*G⁻¹=F*A*F⁻¹ :=
  crossoverCholeskyConeReadout_commonScale_conjugation (-crossoverCholeskyMeanLogPath k x) x t A

end NHBandPoisson
