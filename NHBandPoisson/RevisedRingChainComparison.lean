module

public import NHBandPoisson.RevisedRingChainStep

/-! The first bound of (C.10) on a cut ring. We carry both the comparison
for the chain and the one for its principal tail. In this formulation all
the block weights may be arbitrary polynomials with nonnegative coefficients. -/

@[expose] public noncomputable section

open Matrix MvPolynomial
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedRing

variable {I : Type*} {n : ℕ} {ρ : ℝ}

structure Matched (M K : EdgeMat I (n+1)) (ρ : ℝ) : Prop where
  det : M.det = K.det
  tail_det : (tailMat M).det = (tailMat K).det
  pos : Nonneg M.det
  tail_pos : Nonneg (tailMat M).det
  tail_bound : Le (constrainedDet (tailMat M)) (C (chainPrice ρ) * constrainedDet (tailMat K))
  gain : ∀ t u, Le (adjustedGain M ρ t) (C (chainPrice ρ) * adjustedGain K (-ρ) u)

namespace Matched

variable {M K : EdgeMat I (n+1)}

theorem one (hρ : 0 < ρ) :
    Matched (0 : EdgeMat I 1) 0 ρ := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · rw [Matrix.det_zero]
    exact ColumnPoly.Nonneg.zero
  · rw [Matrix.det_isEmpty]
    exact ColumnPoly.Nonneg.one
  · simp only [constrainedDet_eq, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact Le.refl _
  intro t u
  have hgain (x y : ℝ) :
      adjustedGain (0 : EdgeMat I 1) x y = C (-x*y^2) := by
    rw [adjustedGain, rankGain, Matrix.det_zero, sub_zero]
    simp only [zero_add]
    let _ : Subsingleton (Fin (0+1)) := ⟨fun i j ↦ Fin.ext (by omega)⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ 0, vecMulVec_apply, Matrix.det_isEmpty, mul_one]
    simp only [testVec, Fin.cons_zero, map_mul, map_neg, map_pow, map_add, map_one]
    ring
  rw [hgain, hgain, ← map_mul]
  have hle : -ρ*t^2 ≤ chainPrice ρ * (- -ρ*u^2) :=
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (sq_nonneg t)).trans
      (mul_nonneg (sq_nonneg _) (by rw [neg_neg]; positivity))
  simpa using Le.real_mul hle (ColumnPoly.Nonneg.one (I := I))

theorem bound (h : Matched M K ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Le (constrainedDet M) (C (chainPrice ρ) * constrainedDet K) := by
  have hg := h.gain 1 1
  have ht : (testVec (C (1:ℝ)) : Fin (n+1) → MvPolynomial I ℝ) = fun _ ↦ 1 := by
    funext i; cases i using Fin.cases <;> simp [testVec]
  have hs : 1+ρ ≤ chainPrice ρ * (1 + -ρ) := by
    have hm := sub_pos.mpr hρ'
    rw [← sub_eq_add_neg, chainPrice, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1+ρ) hm.le) hρ.le]
  simp only [adjustedGain, ht, rankGain_one, one_pow, mul_one, mul_sub, ← mul_assoc,
    ← map_mul, ← h.tail_det] at hg
  intro d
  have hx := hg d
  rw [coeff_sub, coeff_sub] at hx
  have hy := Le.real_mul hs h.tail_pos d
  linarith only [hx,hy]

theorem step (h : Matched M K ρ) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {w : MvPolynomial I ℝ} (hw : Nonneg w) {a c r s : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : a*r^2 ≤ ρ^2*c) (he : r^2 = s^2) :
    Matched (chainExtend M w a c r) (chainExtend K w a c s) ρ := by
  have hs : a*s^2 ≤ ρ^2*c := he ▸ hr
  have h₀ : 0 ≤ c-a*r^2 := sub_nonneg.mpr (hr.trans
    (mul_le_of_le_one_left hc (by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ'.le)])))
  have hA := (ColumnPoly.Nonneg.const ha).mul hw
  have hB := (ColumnPoly.Nonneg.const h₀).mul hw
  have hC := (ColumnPoly.Nonneg.const hc).mul hw
  constructor
  · rw [chainExtend_det,chainExtend_det,h.det,h.tail_det,he]
  · rw [chainExtend_tail,chainExtend_tail,headBump_det,headBump_det,h.det,h.tail_det]
  · rw [chainExtend_det]
    exact hA.mul (h.pos.add (hB.mul h.tail_pos))
  · rw [chainExtend_tail,headBump_det]
    exact h.pos.add (hC.mul h.tail_pos)
  · rw [chainExtend_tail, chainExtend_tail, ← rankGain_one, ← rankGain_one,
      headBump_rankGain, headBump_rankGain]
    simp only [Function.comp_def, rankGain_one, mul_add, mul_left_comm
      (C (chainPrice ρ)) (C c * w)]
    exact (h.bound hρ hρ').add (h.tail_bound.mul_left hC)
  intro t u
  have hcost := Le.real_mul (stepCost_le ha hρ hρ' hr hs t u) (hw.mul h.tail_pos)
  have hneg : -ρ*t^2 ≤ chainPrice ρ * (- -ρ*u^2) :=
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (sq_nonneg t)).trans
      (mul_nonneg (sq_nonneg _) (by rw [neg_neg]; positivity))
  have hg := ((((h.gain (1-r*t) (1-s*u)).mul_left hA).add hcost).add
    (Le.real_mul hneg h.pos)).add (h.tail_bound.mul_left (hA.mul hB))
  rw [chainExtend_gain, chainExtend_gain, ← h.det, ← h.tail_det, ← he]
  simp only [map_mul] at hg ⊢
  apply hg.trans
  intro d
  exact le_of_eq (congrArg (fun p : MvPolynomial I ℝ ↦ p.coeff d) (by ring))

end Matched

end NHBandPoisson.RevisedRing
