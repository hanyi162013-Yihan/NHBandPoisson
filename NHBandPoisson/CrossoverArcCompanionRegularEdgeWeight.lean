module

public import NHBandPoisson.CrossoverArcCompanionRadialSplit
public import NHBandPoisson.CrossoverSplitAngularProduct

/-! On retained edges a spatial source perturbs the exact zero-source
radial moment by at most an exponential of its total squared magnitude. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

private theorem norm_truncatedExp_le (k : ℕ) (z : ℂ) :
    ‖crossoverTruncatedExp k z‖ ≤ Real.exp ‖z‖ := by
  unfold crossoverTruncatedExp
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial ‖z‖).sum_le_tsum _ (fun _ _ ↦ by positivity)

theorem norm_crossoverArc_spatialRadialMoment_le_zero (k : ℕ) {W q : ℝ} {T : ℂ}
    (hW : 0 < W) (hq : 0 ≤ q) (hT : 1/2 ≤ ‖T‖) :
    ‖crossoverRankOneRadialMoment k 0 W (q:ℂ) T‖ ≤
      ‖crossoverRankOneRadialMoment k 0 W 0 T‖*Real.exp (2*W*q) := by
  have hn : 0 < ‖T‖ := lt_of_lt_of_le (by norm_num) hT
  have hsum : crossoverTruncatedExp k 0 = 1 := by
    unfold crossoverTruncatedExp
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  rw [crossoverRankOneRadialMoment_zero_eq_truncatedExp _ hW.ne' _ _ (norm_pos_iff.mp hn),
    crossoverRankOneRadialMoment_zero_eq_truncatedExp _ hW.ne' 0 _ (norm_pos_iff.mp hn)]
  simp only [mul_zero,zero_div,hsum,mul_one,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_truncatedExp_le _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hW.le,Real.norm_of_nonneg hq,div_le_iff₀ hn]
  nlinarith only [mul_nonneg (mul_nonneg hW.le hq) (sub_nonneg.mpr hT)]

theorem norm_prod_crossoverArcCompanionRadialMoment_regular_le {l : ℕ}
    (k : ℕ) (D : Finset (Fin (l+1))) (a g : Fin (l+1) → ℂ) (w : ℂ) (y : Fin (l+1) → ℝ)
    (hy : ∀ i ∉ D, |y i| ≤ 1/2) :
    let S := crossoverRegularScalarEdges D
    let W := (k+1:ℝ)
    let q (i : Fin (l+1)) := ‖a i+w*g i‖^2
    let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
    ‖∏ i∈S, crossoverArcCompanionRadialMoment k 0 a g w y i‖ ≤
      ‖∏ i∈S, crossoverRankOneRadialMoment k 0 W 0 (T i)‖*Real.exp (2*W*(∑ i∈S, q i)) := by
  intro S W q T
  have h (i : Fin (l+1)) (hi : i ∈ S) : 1/2 ≤ ‖T i‖ := by
    have hp := (Finset.mem_filter.mp hi).2
    have hT := norm_crossoverRankOneAngularFactor_sub_one_le (y ((finRotate (l+1)).symm i)) (y i)
    have h₁ := norm_add_le (T i) (1-T i)
    rw [add_sub_cancel,norm_one,norm_sub_rev] at h₁
    change ‖T i-1‖ ≤ _ at hT
    linarith only [hT,h₁,hy _ hp.1,hy _ hp.2]
  rw [norm_prod, norm_prod]
  calc
    _ ≤ ∏ i∈S, ‖crossoverRankOneRadialMoment k 0 W 0 (T i)‖*Real.exp (2*W*q i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i hi ↦
        norm_crossoverArc_spatialRadialMoment_le_zero k (by unfold W; positivity) (sq_nonneg _) (h i hi))
    _ = _ := by rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]

end NHBandPoisson
