module

public import NHBandPoisson.RevisedRingSchur
public import NHBandPoisson.RevisedRingPairing

/-! A local version of the chain Gram comparison. The potential carried
at the first edge allows induction on a polynomial chain without choosing
a monomial or enumerating its free component. -/

@[expose] public noncomputable section

open Matrix MvPolynomial
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedRing

def chainPrice (ρ : ℝ) := ((1+ρ)/(1-ρ))^2

def stepCost (a c r ρ t : ℝ) :=
  a*(1+ρ)*(1-r*t)^2 + (c-a*r^2)*t^2 - (1+ρ)*c*t^2

variable {a c r s ρ : ℝ}

theorem stepCost_upper (ha : 0 ≤ a) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hr : a*r^2 ≤ ρ^2*c) (t : ℝ) :
    stepCost a c r ρ t ≤ a * (1+ρ) / (1-ρ) := by
  rw [le_div_iff₀ (sub_pos.mpr hρ')]
  apply (mul_le_mul_iff_right₀ hρ).mp
  have h₁ := mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1+ρ))
    (sq_nonneg (ρ + (1-ρ)*r*t))
  have h₂ := mul_le_mul_of_nonneg_right hr (mul_nonneg (sub_nonneg.mpr hρ'.le) (sq_nonneg t))
  unfold stepCost
  linarith only [h₁,h₂]

theorem stepCost_lower (ha : 0 ≤ a) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hr : a*r^2 ≤ ρ^2*c) (t : ℝ) :
    a * (1-ρ) / (1+ρ) ≤ stepCost a c r (-ρ) t := by
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hρ).mp
  have h₁ := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hρ'.le))
    (sq_nonneg (ρ - (1+ρ)*r*t))
  have h₂ := mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith : 0 ≤ 1+ρ) (sq_nonneg t))
  unfold stepCost
  linarith only [h₁,h₂]

theorem stepCost_le (ha : 0 ≤ a) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hr : a*r^2 ≤ ρ^2*c) (hs : a*s^2 ≤ ρ^2*c) (t u : ℝ) :
    stepCost a c r ρ t ≤ chainPrice ρ * stepCost a c s (-ρ) u := by
  have h := sub_pos.mpr hρ'
  refine (stepCost_upper ha hρ hρ' hr t).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (stepCost_lower ha hρ hρ' hs u)
    (sq_nonneg ((1+ρ)/(1-ρ))))
  exact le_of_eq (by field_simp)

variable {I : Type*} {n : ℕ}

def adjustedGain (A : EdgeMat I (n+1)) (ρ t : ℝ) :=
  rankGain A (testVec (C t)) - C ((1+ρ)*t^2) * (tailMat A).det

def chainExtend (A : EdgeMat I (n+1)) (w : MvPolynomial I ℝ) (a c r : ℝ) :=
  extend A (C a * w) (C (a*r) * w) (C c * w)

theorem chainExtend_det (A : EdgeMat I (n+1)) (w : MvPolynomial I ℝ) (a c r : ℝ) :
    (chainExtend A w a c r).det =
      C a * w * (A.det + C (c-a*r^2) * w * (tailMat A).det) := by
  unfold chainExtend
  rw [extend_det _ _ _ _ (C r) (by rw [map_mul]; ring)]
  rw [map_sub,map_mul,map_mul,map_pow]
  ring

theorem chainExtend_tail (A : EdgeMat I (n+1)) (w : MvPolynomial I ℝ) (a c r : ℝ) :
    tailMat (chainExtend A w a c r) = headBump A (C c * w) :=
  RevisedOpen.border_delete _ _ _ _

theorem chainExtend_gain (A : EdgeMat I (n+1)) (w : MvPolynomial I ℝ) (a c r ρ t : ℝ) :
    adjustedGain (chainExtend A w a c r) ρ t =
      C a * w * adjustedGain A ρ (1-r*t) +
      C (stepCost a c r ρ t) * (w * (tailMat A).det) +
      C (-ρ*t^2) * A.det + (C a * w * (C (c-a*r^2) * w)) * constrainedDet (tailMat A) := by
  rw [adjustedGain, chainExtend_tail, headBump_det, chainExtend,
    extend_rankGain _ _ _ _ (C r) _ (by rw [map_mul]; ring), adjustedGain]
  unfold stepCost
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one]
  ring

end NHBandPoisson.RevisedRing
