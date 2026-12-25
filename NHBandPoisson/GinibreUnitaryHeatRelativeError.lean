module

public import NHBandPoisson.GinibreUnitaryHeatLocal

/-! The absolute error of the local heat formula is exponentially
small relative to the zero-lift Gaussian throughout a fixed ball. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem ginibreHeatAngles_sum_sq_le_one (k : ℕ) (θ : Fin k → ℝ)
    (hθ : ∀ i, |θ i| ≤ ginibreHeatChartRadius k) :
    (∑ i : Fin k, (θ i)^2) ≤ 1 := by
  have hR : (k:ℝ)*(ginibreHeatCauchyRadius k)^2≤1 :=
    ginibreHeatCauchyRadius_rank_sq_le k
  calc
    _ ≤ ∑ _ : Fin k, (ginibreHeatCauchyRadius k)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (abs_nonneg (θ i))
        ((hθ i).trans (ginibreHeatChartRadius_lt k).le) 2
      simpa only [sq_abs] using h
    _ = (k:ℝ)*(ginibreHeatCauchyRadius k)^2 := by simp [nsmul_eq_mul]
    _ ≤ 1 := hR

theorem exists_norm_ginibreHeatAngleReadout_relative (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (t : ℝ) (θ : Fin k → ℝ), 0<t → t≤1 →
      (∀ i, |θ i|<ginibreHeatChartRadius k) →
      ‖((ginibreUnitaryWrapSinc θ:ℂ)*ginibreHeatAngleReadout t θ) /
        ((ginibreHeatAnglePrefactor k t * ginibreHeatDiagonalGaussian t θ:ℝ):ℂ)-1‖ ≤
        C*Real.exp (-1/(2*t)) := by
  obtain ⟨C,hC,hAbs⟩ := exists_norm_ginibreHeatAngleReadout_local k
  refine ⟨C,hC,fun t θ ht ht1 hθ ↦ ?_⟩
  let G := ginibreHeatDiagonalGaussian t θ
  let Q := ginibreHeatAnglePrefactor k t
  let Z := (ginibreUnitaryWrapSinc θ:ℂ)*ginibreHeatAngleReadout t θ
  have hQ : 0<Q := ginibreHeatAnglePrefactor_pos k t ht
  have hG : 0<G := Real.exp_pos _
  have hQG : 0<Q*G := mul_pos hQ hG
  have he : ((Q*G:ℝ):ℂ)≠0 := by exact_mod_cast hQG.ne'
  have hExp : Real.exp (-1/(2*t)) ≤ G := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := ginibreHeatAngles_sum_sq_le_one k θ (fun i ↦ (hθ i).le)
    linarith
  have hL : Real.exp (-1/t) / G ≤ Real.exp (-1/(2*t)) := by
    apply (div_le_iff₀ hG).mpr
    calc
      _ = Real.exp (-1/(2*t))*Real.exp (-1/(2*t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)
  change ‖Z/((Q*G:ℝ):ℂ)-1‖≤_
  rw [show Z/((Q*G:ℝ):ℂ)-1 = (Z-((Q*G:ℝ):ℂ))/((Q*G:ℝ):ℂ) by
    rw [sub_div,div_self he],norm_div,Complex.norm_real,Real.norm_of_nonneg hQG.le]
  calc
    _ ≤ (Q*C*Real.exp (-1/t))/(Q*G) :=
      div_le_div_of_nonneg_right (hAbs t θ ht ht1 hθ) hQG.le
    _ = C*(Real.exp (-1/t)/G) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hL hC.le

end NHBandPoisson
