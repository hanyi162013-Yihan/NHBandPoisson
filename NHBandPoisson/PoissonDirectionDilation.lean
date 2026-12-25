module

public import NHBandPoisson.GaussianProjectiveChart

/-! Section 6.2, equation (6.6). A dilation of the coordinates off the pin
replaces the cutoff integration by parts. The energy may have any
nonnegative diagonal spectrum. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W m : ℕ}


def directionBound (c : ℝ) := 16/c^2

def directionDilate (c : ℝ) := (1-c/2)⁻¹

theorem directionDilate_one_le {c : ℝ} (hc : 0<c) (hc' : c≤1) : 1 ≤ directionDilate c :=
  (one_le_inv₀ (by linarith : 0<1-c/2)).mpr (by linarith)

private theorem direction_energy {c s E F : ℝ} (hc : 0<c) (hc' : c≤1)
    (hs : 0≤s) (hs' : s≤1) (he : E≤1-c) (hf : (1-c/2*s)*F≤E) :
    F-E ≤ (c/2-c^2/4)*s := by
  have h1 : 0 < 1-c/2*s := by nlinarith
  have h2 : c/2-c^2/4 ≥ 0 := by nlinarith
  have h3 : c/2*E ≤ (1-c/2)*(c/2-c^2/4) := by
    nlinarith only [mul_le_mul_of_nonneg_left he hc.le,pow_nonneg hc.le 3]
  have h4 := h3.trans (mul_le_mul_of_nonneg_right
    (show 1-c/2≤1-c/2*s by nlinarith) h2)
  apply le_of_mul_le_mul_left _ h1
  linarith only [hf,mul_le_mul_of_nonneg_right h4 hs]

theorem direction_dilated_weight {c s E F : ℝ} (hc : 0<c) (hc' : c≤1)
    (hs : 0≤s) (hs' : s≤1) (he : E≤1-c) (hf : (1-c/2*s)*F≤E)
    (hw : W ≤ m+2) :
    (W:ℝ)*s * (s^(m+2)*Real.exp (-(W:ℝ)*E)) ≤
      directionBound c * (directionDilate c)^m *
        (((1-c/2)*s/(1-c/2*s))^(m+2)*Real.exp (-(W:ℝ)*F)) := by
  let q := 1-c/2
  let u := 1-c/2*s
  have hq : 1/2 ≤ q := by unfold q; linarith
  have hq' : 0<q := by linarith
  have hu : 0<u := by unfold u; nlinarith
  have hc2 : 0<c^2 := by positivity
  have hK : 0<directionBound c := by unfold directionBound; positivity
  have hExp : Real.exp (c/2*s) ≤ u⁻¹ := by
    rw [← inv_inv (Real.exp _),← Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hu).mpr
      (by unfold u; linarith only [Real.add_one_le_exp (-(c/2*s))])
  let x := c^2/4*(W:ℝ)*s
  have hx : 0 ≤ x := by unfold x; positivity
  have hE : Real.exp x * Real.exp (-(W:ℝ)*E) ≤
      (u⁻¹)^(m+2)*Real.exp (-(W:ℝ)*F) := by
    have h0 := direction_energy hc hc' hs hs' he hf
    have h1 : (W:ℝ) ≤ ((m+2:ℕ):ℝ) := by exact_mod_cast hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_nonneg _) hExp (m+2)) (Real.exp_nonneg _))
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold x
    linarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg W : (0:ℝ)≤W),
      mul_le_mul_of_nonneg_right h1 (show 0≤c/2*s by positivity)]
  have hScale : (W:ℝ)*s ≤ directionBound c*q^2*Real.exp x := by
    have h1 : 1/4 ≤ q^2 := by nlinarith
    calc
      _ = directionBound c*(1/4)*x := by unfold directionBound x; field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1 hK.le)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)) hx (by positivity)
  calc
    _ ≤ directionBound c*q^2*Real.exp x*(s^(m+2)*Real.exp (-(W:ℝ)*E)) :=
      mul_le_mul_of_nonneg_right hScale (by positivity)
    _ = (directionBound c*q^2*s^(m+2))*(Real.exp x*Real.exp (-(W:ℝ)*E)) := by ring
    _ ≤ (directionBound c*q^2*s^(m+2))*((u⁻¹)^(m+2)*Real.exp (-(W:ℝ)*F)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by
      change _ = directionBound c*(q⁻¹)^m*((q*s/u)^(m+2)*_)
      rw [div_eq_mul_inv,mul_pow,mul_pow,pow_add q,inv_pow]
      field_simp
      rw [mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ hq'.ne',one_pow,mul_one]

end NHBandPoisson

