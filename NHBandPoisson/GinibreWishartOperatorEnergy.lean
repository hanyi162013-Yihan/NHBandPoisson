module

public import NHBandPoisson.GinibreWishartQuadraticMoments
public import NHBandPoisson.GinibreRingAugmentedRadialChart

/-! Clipped Wishart energy in the operator norm used by the scalar chart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ} {J : Type*} [Fintype J]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreWishartFieldClippedOperatorEnergy (S : J → M) : ℝ :=
  ∑ i, min 1 (‖S i-1‖^2)

theorem ginibreWishartFieldClippedOperatorEnergy_nonneg (S : J → M) :
    0≤ginibreWishartFieldClippedOperatorEnergy S := Finset.sum_nonneg fun _ _ ↦ le_min zero_le_one (sq_nonneg _)

set_option maxHeartbeats 1600000 in
theorem measurable_ginibreWishartFieldClippedOperatorEnergy :
    Measurable (ginibreWishartFieldClippedOperatorEnergy (k:=k) (J:=J)) := by
  unfold ginibreWishartFieldClippedOperatorEnergy
  apply Finset.measurable_fun_sum
  intro i _
  have h : Measurable (fun S : J → M ↦ S i-(1:M)) := (measurable_pi_apply i).sub_const _
  exact measurable_const.min (h.norm.pow_const 2)

theorem ginibreWishartFieldClippedOperatorEnergy_eq (S : J → M) (hS : ∀ i, ‖S i-1‖≤1) :
    ginibreWishartFieldClippedOperatorEnergy S=∑ i, ‖S i-1‖^2 := by
  unfold ginibreWishartFieldClippedOperatorEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [min_eq_right (pow_le_one₀ (norm_nonneg _) (hS i))]

theorem ginibreWishartFieldClippedOperatorEnergy_le (hk : 0<k) (S : J → M) :
    ginibreWishartFieldClippedOperatorEnergy S≤(k:ℝ)^2*ginibreWishartFieldClippedDeviationSq S := by
  unfold ginibreWishartFieldClippedOperatorEnergy ginibreWishartFieldClippedDeviationSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let A := S i-1
  let e := ginibreRadialEntryNorm A
  have he : 0≤e := by
    unfold e ginibreRadialEntryNorm
    exact @norm_nonneg M Matrix.seminormedAddCommGroup.toSeminormedAddGroup A
  have hOp : ‖A‖≤(k:ℝ)*e := l2_norm_le_ginibreRadialEntryNorm A
  have hk' : (1:ℝ)≤k := by exact_mod_cast Nat.succ_le_of_lt hk
  change min 1 (‖A‖^2)≤(k:ℝ)^2*min 1 (e^2)
  by_cases h : e≤1
  · rw [min_eq_right (pow_le_one₀ he h),← mul_pow]
    exact (min_le_right _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hOp 2)
  · rw [min_eq_left (one_le_pow₀ (le_of_lt (not_le.mp h))),mul_one]
    exact (min_le_left _ _).trans (one_le_pow₀ hk')

theorem exists_lintegral_pow_ginibreWishartOperatorEnergy_le (hk : 0<k) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ {J : Type*} [Fintype J] [Nonempty J] {W : ℕ}, 0<W →
      (∫⁻ R : J → M, ENNReal.ofReal (ginibreWishartFieldClippedOperatorEnergy R^p)
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤
          ENNReal.ofReal (C*((Fintype.card J:ℝ)/W)^p) := by
  obtain ⟨C,hC,hPow⟩ := exists_lintegral_pow_ginibreWishartFieldClippedDeviationSq_le hk p
  let D := ((k:ℝ)^2)^p
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hD : 0<D := by unfold D; positivity
  refine ⟨D*C,mul_pos hD hC,?_⟩
  intro J _ _ W hW
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)
  calc
    _ ≤ ∫⁻ S : J → M, ENNReal.ofReal D*ENNReal.ofReal (ginibreWishartFieldClippedDeviationSq S^p) ∂μ := by
      apply lintegral_mono
      intro S
      change ENNReal.ofReal (ginibreWishartFieldClippedOperatorEnergy S^p)≤
        ENNReal.ofReal D*ENNReal.ofReal (ginibreWishartFieldClippedDeviationSq S^p)
      rw [← ENNReal.ofReal_mul hD.le,← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ginibreWishartFieldClippedOperatorEnergy_nonneg S)
        (ginibreWishartFieldClippedOperatorEnergy_le hk S) p)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc,ENNReal.ofReal_mul hD.le]
      exact mul_le_mul' le_rfl (hPow hW)

theorem exists_lintegral_exp_ginibreWishartOperatorEnergy_le (hk : 0<k) :
    ∃ C > (0:ℝ), ∀ {J : Type*} [Fintype J] {W : ℕ}, 0<W →
      ∀ {a : ℝ}, 0≤a → a*(k:ℝ)^2≤(W:ℝ)/128 →
      (∫⁻ S : J → M, ENNReal.ofReal (Real.exp (a*ginibreWishartFieldClippedOperatorEnergy S))
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤
          ENNReal.ofReal (Real.exp (C*a*((Fintype.card J:ℝ)/W))) := by
  obtain ⟨C,hC,hExp⟩ := exists_lintegral_exp_ginibreWishartFieldClippedDeviationSq_le hk
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  refine ⟨C*(k:ℝ)^2,by positivity,?_⟩
  intro J _ W hW a ha hSmall
  refine (lintegral_mono (g:=fun S ↦ ENNReal.ofReal
    (Real.exp ((a*(k:ℝ)^2)*ginibreWishartFieldClippedDeviationSq S))) fun S ↦ ?_).trans
      ((hExp hW (mul_nonneg ha (sq_nonneg _)) hSmall).trans_eq (by congr 2; ring))
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ginibreWishartFieldClippedOperatorEnergy_le hk S) ha

end NHBandPoisson
