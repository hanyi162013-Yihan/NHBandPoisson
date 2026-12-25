module

public import NHBandPoisson.CrossoverArcPhysicalBackgroundMoments
public import NHBandPoisson.CrossoverRankOneRegularLikelihoodWindingBound

/-! The physical winding weight absorbs the full growth of each fixed
background moment, leaving a summable Gaussian envelope. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set

namespace NHBandPoisson

theorem exists_integral_norm_pow_crossoverArcCutPhysicalBackground_winding_le
    {p : ℕ} (hp : 0<p) {A : ℝ} (hA : 0<A) :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤A → ∀ m : ℤ, ∀ ρ∈Ioc 0 r,
      let W := ((k+1:ℕ):ℝ)
      let ν := crossoverGaussianBlockLaw (l+1)
      let U := crossoverArcCutPhysicalBackground (l:=l) ρ k m
      Integrable (fun x ↦ ‖U x‖^p) (ν.prod ν) ∧
        crossoverRankOneReferenceWindingWeight 0 W (l+1) m*(∫ x,‖U x‖^p ∂ν.prod ν)≤
          K*crossoverGaussianWindingWeight (3*A) m := by
  obtain ⟨s,C,hs,hC,N,H⟩ := exists_integral_norm_pow_crossoverArcCutPhysicalBackground_le hp
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (12*C)
  let r := min s (Real.sqrt (1/(12*C)))
  let K := 2*Real.exp (C*A)
  refine ⟨r,K,lt_min hs (Real.sqrt_pos.mpr (by positivity)),by unfold K; positivity,max N N₁,?_⟩
  intro k hk l hl hR m ρ hρ W ν U
  obtain ⟨hI,hM⟩ := H k ((le_max_left _ _).trans hk) l hl m ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  refine ⟨hI,?_⟩
  let d := crossoverRankOneWindingMean (l+1) m
  by_cases hd : |d|≤ρ
  · have hSq := pow_le_pow_left₀ (abs_nonneg d) (hd.trans (hρ.2.trans (min_le_right _ _))) 2
    rw [sq_abs,Real.sq_sqrt (by positivity)] at hSq
    have hSmall : C*d^2≤1/12 := by
      refine (mul_le_mul_of_nonneg_left hSq hC.le).trans_eq ?_
      field_simp [hC.ne']
    have hWide : C≤(1/12)*W := by
      have hh : (12*C)≤W := hN₁.le.trans ((Nat.cast_le.mpr ((le_max_right _ _).trans hk)).trans
        (Nat.cast_le.mpr (Nat.le_succ k)))
      linarith only [hh]
    have hw := crossoverRankOneReferenceWindingWeight_mul_exp_cost_le m (show 0<W by unfold W; positivity)
      hA zero_lt_one hC.le (q:=0) (by norm_num) hR hSmall hWide
    refine (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm,← mul_assoc]
    simpa only [K,W,crossoverRankOneReferenceWindingWeight,div_one,mul_assoc] using mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2)
  · have hU (x) : U x=0 := by
      apply indicator_of_notMem
      intro hx
      exact hd (abs_crossoverRankOneWindingMean_le_of_chart hx)
    simp only [hU,norm_zero,zero_pow hp.ne',integral_zero,mul_zero]
    exact mul_nonneg (by unfold K; positivity) (Real.exp_nonneg _)

end NHBandPoisson
