module

public import NHBandPoisson.GinibreFrameClippingBox
public import Mathlib.Algebra.Order.Chebyshev

/-! The sum of fourth powers of the Frobenius sizes of the closed
increments is bounded by a clipped tangent quartic and a quadratic
cost in the constant correction. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U" => (K → RingIncrements (n+1))

def ginibreFrameFieldQuartic (y : I → X) : ℝ :=
  ∑ i, (ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (y i)))^2

theorem ginibreFrameFieldQuartic_nonneg (y : I → X) :
    0≤ginibreFrameFieldQuartic y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem measurable_ginibreFrameFieldQuartic :
    Measurable (ginibreFrameFieldQuartic (k:=k) (n:=n)) := by
  unfold ginibreFrameFieldQuartic
  simp_rw [ginibreHermitianFrobeniusSq_eq_component]
  apply Finset.measurable_fun_sum
  intro i _
  refine (Finset.measurable_fun_sum _ fun p _ ↦ ?_).pow_const 2
  have h := (ginibreHermitianTangentComponentLinear (k:=k+1) p).toContinuousLinearMap.continuous
  exact (h.measurable.comp (measurable_pi_apply i)).pow_const 2

private theorem shifted_fourth_le_clipped_add_quadratic {ε a b : ℝ}
    (h : |a+b|≤ε) :
    (a+b)^4≤16*min (a^4) (ε^2*a^2)+4*ε^2*b^2 := by
  let s := |a+b|
  have hs : 0≤s := abs_nonneg _
  have hS : s^2≤ε^2 := pow_le_pow_left₀ hs h 2
  have hSq : s^2=(a+b)^2 := sq_abs _
  have hFourth : s^4=(a+b)^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,hSq]
  rw [← hFourth]
  by_cases hb : 2*|b|≤s
  · have h₂ : s≤2*|a| := by
      have ht := abs_add_le a b
      linarith only [hb,ht]
    have h₂sq := pow_le_pow_left₀ hs h₂ 2
    rw [mul_pow,sq_abs a] at h₂sq
    have hA : s^4≤16*a^4 := by
      have hP := pow_le_pow_left₀ (sq_nonneg s) h₂sq 2
      nlinarith only [hP]
    have hB : s^4≤16*(ε^2*a^2) := by
      have hP := mul_le_mul hS h₂sq (sq_nonneg s) (sq_nonneg ε)
      have hN := mul_nonneg (sq_nonneg ε) (sq_nonneg a)
      nlinarith only [hP,hN]
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact (le_min hA hB).trans (le_add_of_nonneg_right (by positivity))
  · have h₂sq := pow_le_pow_left₀ hs (le_of_lt (lt_of_not_ge hb)) 2
    rw [mul_pow,sq_abs b] at h₂sq
    have hP := mul_le_mul hS h₂sq (sq_nonneg s) (sq_nonneg ε)
    have hA : s^4≤4*ε^2*b^2 := by nlinarith only [hP]
    exact hA.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (le_min (by positivity) (by positivity))))

theorem ginibreFrameFieldQuartic_le_coordinateFourth (y : I → X) :
    ginibreFrameFieldQuartic y≤(Fintype.card K:ℝ)*
      ∑ t : I × K, (ginibreFrameFieldCoordinates y t)^4 := by
  unfold ginibreFrameFieldQuartic
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [ginibreHermitianFrobeniusSq_eq_component]
  have h := sq_sum_le_card_mul_sum_sq (s:=Finset.univ)
    (f:=fun p : K ↦ (ginibreHermitianTangentComponent (y i) p)^2)
  simpa only [Finset.card_univ,← pow_mul,ginibreFrameFieldCoordinates,WithLp.ofLp_toLp] using h

theorem ginibreFrameClosedQuartic_le {ε : ℝ} (x : U) (hx : x∈ginibreFrameClippingBox ε) :
    ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x) ≤
      (Fintype.card K:ℝ)*(16*ginibreFrameTangentClippedQuartic ε x +
        4*ε^2*(n+1:ℝ)*ginibreFrameClosedTangentShiftSize x^2) := by
  let y := ginibreFrameClosedTangentField x
  let a := ginibreFrameTangentCoordinates x
  let b := ginibreFrameFieldCoordinates (n:=n) (fun _ ↦ ginibreFrameClosedTangentShift x)
  have hy : ginibreFrameFieldCoordinates y=a+b := by
    unfold y a b
    rw [ginibreFrameClosedTangentField_eq_shift,ginibreFrameFieldCoordinates_add_constant,
      ginibreFrameFieldCoordinates_tangent]
  have hBox (t : I × K) : |a t+b t|≤ε := by
    have h := hx t.1 t.2
    change |ginibreFrameFieldCoordinates y t|≤ε at h
    rw [hy] at h
    exact h
  refine (ginibreFrameFieldQuartic_le_coordinateFourth y).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hy]
  calc
    _ ≤ ∑ t : I × K, (16*min ((a t)^4) (ε^2*(a t)^2)+4*ε^2*(b t)^2) :=
      Finset.sum_le_sum fun t _ ↦ shifted_fourth_le_clipped_add_quadratic (hBox t)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
      have hb : ‖b‖^2=(n+1:ℝ)*ginibreFrameClosedTangentShiftSize x^2 := by
        unfold b
        rw [norm_ginibreFrameFieldCoordinates_constant_sq,ginibreFrameClosedTangentShiftSize_sq]
      rw [hb]
      change 16*ginibreFrameTangentClippedQuartic ε x+_ = _
      ring

end NHBandPoisson
