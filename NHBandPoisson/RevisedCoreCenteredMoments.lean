module

public import NHBandPoisson.RevisedCoreCenteredRows
public import NHBandPoisson.SchurFlagVolumeFactor
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities

/-! The fourth and inverse four-thirds moments of normalized Gaussian
images. Both estimates are uniform in the dimensions and singular values. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [Fintype K]

theorem revisedCore_centered_fourth (A : Matrix I K ℂ) (hA : 0 < matrixSquareMass A) :
    (∫⁻ v, ENNReal.ofReal ((directionTotal (A *ᵥ v) / matrixSquareMass A)^2)
      ∂directionGaussian K) ≤ ENNReal.ofReal 2 := by
  have h : ConvexOn ℝ (Ioi 0) (fun t : ℝ ↦ t^2) :=
    (convexOn_pow (𝕜:=ℝ) 2).subset Ioi_subset_Ici_self (convex_Ioi _)
  refine (revisedCore_centered_jensen A hA _ (measurable_id.pow_const 2)
    h (fun _ _ ↦ sq_nonneg _)).trans_eq ?_
  simp only [id_eq,unitCircularGaussian_norm_sq_moment]
  norm_num [Nat.factorial]

private theorem revisedCore_convex_negative_power :
    ConvexOn ℝ (Ioi 0) (fun t : ℝ ↦ t^(-(2/3:ℝ))) := by
  have hlog : ConvexOn ℝ (Ioi 0) (fun t : ℝ ↦ Real.log t * (-(2/3:ℝ))) := by
    refine (strictConcaveOn_log_Ioi.concaveOn.neg.smul
      (by norm_num : (0:ℝ) ≤ 2/3)).congr ?_
    intro x _
    simp only [Pi.neg_apply,smul_eq_mul]
    ring
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [Real.rpow_def_of_pos (show 0<a • x+b • y from hlog.1 hx hy ha hb hab),
    Real.rpow_def_of_pos (show 0<x from hx),Real.rpow_def_of_pos (show 0<y from hy)]
  exact (Real.exp_le_exp.mpr (hlog.2 hx hy ha hb hab)).trans
    (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)

theorem revisedCore_centered_inverse (A : Matrix I K ℂ) (hA : 0 < matrixSquareMass A) :
    (∫⁻ v, ENNReal.ofReal ((directionTotal (A *ᵥ v) / matrixSquareMass A)^(-(2/3:ℝ)))
      ∂directionGaussian K) ≤ ENNReal.ofReal 4 := by
  refine (revisedCore_centered_jensen A hA _ (measurable_realRpow_const _)
    revisedCore_convex_negative_power (fun _ ht ↦ Real.rpow_nonneg ht.le _)).trans ?_
  have h := lintegral_circularGaussian_inverseSquaredPower_le
    (by norm_num : (0:ℝ≥0)<1/2) 0 (by norm_num : (0:ℝ)<2/3) (by norm_num)
  norm_num only [sub_zero,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
    show (2:ℝ)*(1/2)=1 by norm_num,Real.one_rpow,mul_one,
    show (1:ℝ)+(1-2/3)⁻¹=4 by norm_num] at h
  exact h

theorem revisedCore_sqrt_ratio_young {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt x / Real.sqrt y ≤ x^2 + y^(-(2/3:ℝ)) := by
  have h := Real.young_inequality_of_nonneg (Real.sqrt_nonneg x)
    (inv_nonneg.mpr (Real.sqrt_nonneg y)) (show Real.HolderConjugate 4 (4/3) by
      rw [Real.holderConjugate_iff]; norm_num)
  rw [div_eq_mul_inv]
  refine h.trans (add_le_add ?_ ?_)
  · have hP : Real.sqrt x ^ (4:ℝ) = x^2 := by
      rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,show (4:ℕ)=2*2 by decide,
        pow_mul,Real.sq_sqrt hx]
    rw [hP]
    exact div_le_self (sq_nonneg _) (by norm_num)
  · have hP : (Real.sqrt y)⁻¹ ^ (4/3:ℝ) = y^(-(2/3:ℝ)) := by
      rw [← Real.rpow_neg_eq_inv_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hy]
      norm_num
    rw [hP]
    exact div_le_self (Real.rpow_nonneg hy _) (by norm_num)

end NHBandPoisson
