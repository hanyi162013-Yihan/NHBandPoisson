module

public import NHBandPoisson.GrowingDensityClippedPathMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The logarithmic good box and padding radii in the Step 5
moment estimates for the growing-width density. -/

@[expose] public noncomputable section

namespace NHBandPoisson

/-- The clipping box from the good event makes both Taylor error scales
smaller than the target inverse power in Step 5. -/
theorem growingDensityMoment_box_scale {W K : ℝ} (hW : 1≤W) (hK : 0≤K) :
    let η := K*Real.sqrt (Real.log (2*W)/W)
    let D := 2*((2:ℝ)^(1/8:ℝ))*K
    0≤η ∧ η≤D*W^(-(1/40:ℝ)) ∧ W*η^3≤D^3*W^(-(1/40:ℝ)) := by
  intro η D
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hD : 0≤D := by unfold D; positivity
  have hη : 0≤η := by unfold η; positivity
  have hLog : Real.log (2*W)/W≤(4*((2:ℝ)^(1/4:ℝ)))*W^(-(3/4:ℝ)) := by
    calc
      _ ≤ ((2*W)^(1/4:ℝ)/(1/4))/W := div_le_div_of_nonneg_right
        (Real.log_le_rpow_div (by positivity) (by norm_num)) hW₀.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hW₀.le]
        have h : W^(1/4:ℝ)/W=W^(-(3/4:ℝ)) := by
          rw [show (W:ℝ)=W^(1:ℝ) from (Real.rpow_one _).symm] at *
          simp only [Real.rpow_one] at *
          calc
            W^(1/4:ℝ)/W = W^(1/4:ℝ)/W^(1:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_sub hW₀]; norm_num
        rw [show (2:ℝ)^(1/4:ℝ)*W^(1/4:ℝ)/(1/4)/W =
          (4*((2:ℝ)^(1/4:ℝ)))*(W^(1/4:ℝ)/W) by ring,h]
  have hEta : η≤D*W^(-(3/8:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLog) hK).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      show Real.sqrt (4:ℝ)=2 by norm_num,Real.sqrt_eq_rpow ((2:ℝ)^(1/4:ℝ)),
      Real.sqrt_eq_rpow (W^(-(3/4:ℝ))),
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_mul hW₀.le]
    norm_num [D]
    ring
  have hCube : W*(W^(-(3/8:ℝ)))^3 = W^(-(1/8:ℝ)) := by
    calc
      _ = W^(1:ℝ)*(W^(-(3/8:ℝ)))^((3:ℕ):ℝ) := by rw [Real.rpow_one,Real.rpow_natCast]
      _ = _ := by rw [← Real.rpow_mul hW₀.le,← Real.rpow_add hW₀]; norm_num
  refine ⟨hη,hEta.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hW (by norm_num)) hD),?_⟩
  calc
    W*η^3≤W*(D*W^(-(3/8:ℝ)))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη hEta 3) hW₀.le
    _ = D^3*W^(-(1/8:ℝ)) := by rw [mul_pow,← hCube]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW (by norm_num)) (by positivity)

/-- A logarithmic integer padding radius makes the Green tail at most
the inverse cube of the width, even for the full admissible bulk margin. -/
theorem growingDensityMoment_padding_scale {W δ : ℝ} (hW : 1≤W)
    (hδ : 0<δ) (hδ₁ : δ≤1) {m : ℕ} (hm : 6*Real.log (2*W)/δ≤(m:ℝ)) :
    (1-δ/2)^m≤W^(-(3:ℝ)) := by
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hBase : 0≤1-δ/2 := by linarith
  have hExp : 1-δ/2≤Real.exp (-δ/2) := by linarith [Real.add_one_le_exp (-δ/2)]
  have hLog := (div_le_iff₀ hδ).mp hm
  calc
    (1-δ/2)^m≤(Real.exp (-δ/2))^m := pow_le_pow_left₀ hBase hExp _
    _ = Real.exp ((m:ℝ)*(-δ/2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log (2*W)*(-3)) := Real.exp_le_exp.mpr (by linarith)
    _ = (2*W)^(-(3:ℝ)) := (Real.rpow_def_of_pos (by positivity) _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hW₀ (by linarith) (by norm_num)

end NHBandPoisson
