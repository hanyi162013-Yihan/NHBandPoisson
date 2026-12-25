module

public import NHBandPoisson.RevisedRingInsertion

/-! Local regularity requirements for Appendix C.6, including the
cost of transporting the endpoint at most once through each column. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {δ q τ η T x t p s : ℝ}

def diagonalCap (δ : ℝ) := 1 + 4 / δ

theorem diagonalCap_pos (hδ : 0 < δ) : 0 < diagonalCap δ := by unfold diagonalCap; positivity

theorem regular_margins (hδ : 0 < δ) (hq : 0 ≤ q) (hbulk : δ ≤ 1-q) (hτ : τ ≤ δ/48)
    (hp : |p - 1/3| ≤ τ) (hs : |s - 1/3| ≤ τ)
    (hx : |x - 1/3| ≤ τ) (ht : |t - (1-q)| ≤ τ) :
    Margins (edgeBlock p s (q * beta x t)) (1/16) (diagonalCap δ) := by
  obtain ⟨hb,hb',-⟩ := beta_estimates hδ hq hbulk hτ hx ht
  have hL := (mul_le_of_le_one_left hb (show q ≤ 1 by linarith)).trans hb'
  have hu (y : ℝ) (hy : |y - 1/3| ≤ τ) :
      y + (q * beta x t-1)*y^2 ≤ diagonalCap δ := by
    have h₁ := abs_le.mp hy
    have h₂ : y^2 ≤ 1 := by nlinarith [h₁.1,h₁.2]
    unfold diagonalCap
    exact add_le_add (by linarith [h₁.2]) ((mul_le_mul_of_nonneg_right
      (show q*beta x t-1 ≤ 4/δ by linarith) (sq_nonneg _)).trans
        (mul_le_of_le_one_right (by positivity) h₂))
  exact ⟨(edgeBlock_cutoff hδ hq hbulk hτ hp hs hx ht).1,hu p hp,hu s hs⟩

theorem mass_ratio {S R : ℝ} (hR : 0 ≤ R) (hτ : τ ≤ 1/48)
    (hx : |x-1/3| ≤ τ) (hp : |p-1/3| ≤ τ) (he : x*S = p*R) :
    S ≤ (1+8*τ) * R := by
  have hl := (abs_le.mp hx).1
  have hu := (abs_le.mp hp).2
  have hx' : 1/4 ≤ x := by linarith
  have hp' : p ≤ x*(1+8*τ) := by
    linarith only [hl,hu,mul_le_mul_of_nonneg_right hx' ((abs_nonneg _).trans hx)]
  apply (mul_le_mul_iff_right₀ (show 0 < x by linarith)).mp
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp' hR

/-- Combine the two near-flat ratios, including the +1 in the factorial
of the newly occupied cell. -/
theorem endpoint_ratio {W u S R : ℝ}
    (hδ : 0 < δ) (hq : 0 ≤ q) (hbulk : δ ≤ 1-q)
    (hW : 0 < W) (hη : 0 < η) (hT : 1 ≤ T) (hsize : 1 ≤ W*η)
    (hsmall : T*η ≤ δ/48) (hu' : u ≤ T*η*W)
    (hS : 0 ≤ S) (hR : 0 ≤ R) (hs : S ≤ (1+8*(T*η))*R) :
    let m := W * (1-q) / 3
    u < m ∧ S*(m+u+1) ≤ (1+(32*T/δ)*η)*R*(m-u) := by
  let m := W * (1-q) / 3
  have hT' := zero_lt_one.trans_le hT
  have hl : W*δ/4 ≤ m-u := by
    unfold m
    linarith only [hu',mul_le_mul_of_nonneg_right hsmall hW.le,
      mul_le_mul_of_nonneg_left hbulk hW.le, mul_pos hW hδ]
  have hp : 0 < m-u := lt_of_lt_of_le (by positivity) hl
  have he : 1 ≤ T*η*W := by
    rw [mul_assoc,mul_comm η]
    exact hsize.trans (le_mul_of_one_le_left (by positivity) hT)
  have h₀ : m+u+1 ≤ (1+12*T*η/δ)*(m-u) := by
    have h := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 12*T*η/δ)
    rw [show (12*T*η/δ)*(W*δ/4) = 3*(T*η*W) by field_simp; ring] at h
    linarith only [h,hu',he]
  have h₁ : (1+8*(T*η)) * (1+12*T*η/δ) ≤ 1+(32*T/δ)*η := by
    have hh : 8*(T*η) ≤ 1 := by linarith
    have hl' := mul_le_of_le_one_left (by positivity : 0 ≤ 12*T*η/δ) hh
    have hs' : T*η ≤ T*η/δ := (le_div_iff₀ hδ).mpr
      (mul_le_of_le_one_right (by positivity) (by linarith))
    simp only [div_eq_mul_inv] at hl' hs' ⊢
    linarith only [hl',hs']
  refine ⟨sub_pos.mp hp,?_⟩
  calc
    _ ≤ S*((1+12*T*η/δ)*(m-u)) := mul_le_mul_of_nonneg_left h₀ hS
    _ ≤ ((1+8*(T*η))*R)*((1+12*T*η/δ)*(m-u)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = ((1+8*(T*η))*(1+12*T*η/δ))*R*(m-u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hR) hp.le

end NHBandPoisson.RevisedRing
