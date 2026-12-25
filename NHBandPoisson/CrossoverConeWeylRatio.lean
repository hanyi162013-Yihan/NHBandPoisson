module

public import NHBandPoisson.CrossoverConeWeylDenominator
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Dividing the hyperbolic Weyl denominator by the Euclidean
Vandermonde removes all collision singularities. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def crossoverNormalizedSinh : ℝ→ℝ :=
  dslope (fun x : ℝ ↦ 2*Real.sinh (x/2)) 0

theorem continuous_crossoverNormalizedSinh : Continuous crossoverNormalizedSinh := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold crossoverNormalizedSinh
  by_cases h : x=0
  · subst x
    exact continuousAt_dslope_same.mpr (by fun_prop)
  · exact (continuousAt_dslope_of_ne h).mpr (by fun_prop)

@[simp] theorem crossoverNormalizedSinh_zero : crossoverNormalizedSinh 0=1 := by
  unfold crossoverNormalizedSinh
  rw [dslope_same]
  have h := (((hasDerivAt_id (0:ℝ)).div_const (2:ℝ)).sinh).const_mul (2:ℝ)
  have he : HasDerivAt (fun x : ℝ ↦ 2*Real.sinh (x/2)) 1 0 := by
    simpa [id_eq,Real.cosh_zero] using h
  exact he.deriv

theorem mul_crossoverNormalizedSinh (x : ℝ) : x*crossoverNormalizedSinh x=2*Real.sinh (x/2) := by
  have h := sub_smul_dslope (fun r : ℝ ↦ 2*Real.sinh (r/2)) (0:ℝ) x
  simpa only [crossoverNormalizedSinh,sub_zero,zero_div,Real.sinh_zero,mul_zero,smul_eq_mul] using h

theorem crossoverNormalizedSinh_pos (x : ℝ) : 0<crossoverNormalizedSinh x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have he : crossoverNormalizedSinh x=2*Real.sinh (x/2)/x :=
      (eq_div_iff h.ne).mpr (by rw [mul_comm,mul_crossoverNormalizedSinh])
    rw [he]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num)
      (Real.sinh_neg_iff.mpr (div_neg_of_neg_of_pos h (by norm_num)))) h
  · simp
  · have he : crossoverNormalizedSinh x=2*Real.sinh (x/2)/x :=
      (eq_div_iff h.ne').mpr (by rw [mul_comm,mul_crossoverNormalizedSinh])
    rw [he]
    exact div_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (div_pos h (by norm_num)))) h

def crossoverConeWeylRatio {k : ℕ} (x : Fin k→ℝ) : ℝ :=
  ∏ i,∏ j ∈ Finset.Ioi i,crossoverNormalizedSinh (x j-x i)

theorem continuous_crossoverConeWeylRatio (k : ℕ) :
    Continuous (crossoverConeWeylRatio (k:=k)) :=
  continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦
    continuous_crossoverNormalizedSinh.comp ((continuous_apply j).sub (continuous_apply i))

theorem crossoverConeWeylRatio_pos {k : ℕ} (x : Fin k→ℝ) : 0<crossoverConeWeylRatio x :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ crossoverNormalizedSinh_pos _

@[simp] theorem crossoverConeWeylRatio_zero (k : ℕ) :
    crossoverConeWeylRatio (0:Fin k→ℝ)=1 := by
  simp [crossoverConeWeylRatio]

theorem crossoverConeWeylDenominator_eq_vandermonde_mul_ratio {k : ℕ} (x : Fin k→ℝ) :
    crossoverConeWeylDenominator x=(Matrix.vandermonde x).det*crossoverConeWeylRatio x := by
  rw [crossoverConeWeylDenominator_eq_sinh_prod,Matrix.det_vandermonde]
  unfold crossoverConeWeylRatio
  simp only [← Finset.prod_mul_distrib,mul_crossoverNormalizedSinh]

end NHBandPoisson
