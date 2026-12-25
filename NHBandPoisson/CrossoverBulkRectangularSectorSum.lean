module

public import NHBandPoisson.CrossoverDefectSetSum

/-! The rectangular Wishart defects can be summed with their polynomial
row prices while keeping the charges from the angular and contour rows. -/

@[expose] public noncomputable section

open Filter
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

theorem sum_crossoverBulkRectangularSectorWeights_le {l : ℕ} (a d : Finset (Fin l))
    {v y : ℝ} (hv : 1≤v) (hy : 0≤y) :
    (∑ E : Finset (Fin l),ENNReal.ofReal (v^(a∪d∪E).card*y^E.card)) ≤
      ENNReal.ofReal (v^(a.card+d.card)*(1+v*y)^l) := by
  classical
  have hAll : (∑ E : Finset (Fin l),(v*y)^E.card)=(1+v*y)^l := by
    have hSet : (Finset.univ : Finset (Finset (Fin l))) =
        (Finset.univ : Finset (Fin l)).powerset := by ext; simp
    rw [hSet]
    have h := Finset.sum_erase_add ((Finset.univ : Finset (Fin l)).powerset)
      (fun E ↦ (v*y)^E.card) (Finset.empty_mem_powerset _)
    change crossoverDefectSetSum l (v*y)+(v*y)^(∅ : Finset (Fin l)).card=_ at h
    rw [crossoverDefectSetSum_eq,Finset.card_empty,pow_zero] at h
    linarith only [h]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← hAll,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro E _
  have hCard : (a∪d∪E).card≤a.card+d.card+E.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv hCard) (pow_nonneg hy _)).trans_eq ?_
  rw [pow_add,mul_pow,mul_assoc]

theorem eventually_crossoverBulkRectangularSectorSum_le {H U β P : ℝ}
    (hH : 0≤H) (hU : 0≤U) (hβ : 0<β) (hP : 1≤P) (p : ℕ) :
    ∀ᶠ w : ℝ in atTop, ∀ {l : ℕ}, (l:ℝ)≤H*w → ∀ (a d : Finset (Fin l)) {v : ℝ}, 1≤v →
      v≤P*w^p →
      (∑ E : Finset (Fin l),ENNReal.ofReal (v^(a∪d∪E).card*(U*Real.exp (-β*w))^E.card)) ≤
        ENNReal.ofReal ((P*w^p)^(a.card+d.card)*Real.exp 1) := by
  have h : Tendsto (fun w : ℝ ↦ (β⁻¹^(p+1))*((β*w)^(p+1)*Real.exp (-(β*w)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,mul_zero,neg_mul] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p+1)).comp
        (tendsto_id.const_mul_atTop hβ)).const_mul (β⁻¹^(p+1)))
  have h' : Tendsto (fun w : ℝ ↦ H*P*U*(w^(p+1)*Real.exp (-β*w))) atTop (𝓝 0) := by
    have he (w : ℝ) : (β⁻¹^(p+1))*((β*w)^(p+1)*Real.exp (-(β*w)))=w^(p+1)*Real.exp (-β*w) := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,inv_mul_cancel₀ hβ.ne',one_mul,neg_mul]
    simp_rw [he] at h
    simpa only [mul_zero] using h.const_mul (H*P*U)
  filter_upwards [eventually_ge_atTop (1:ℝ),h'.eventually_le_const zero_lt_one] with w hw hsmall
  intro l hL a d v hv hUpper
  have hw₀ : 0≤w := zero_le_one.trans hw
  let y := U*Real.exp (-β*w)
  have hy : 0≤y := by unfold y; positivity
  have hScale : (l:ℝ)*(v*y)≤1 := by
    refine (mul_le_mul hL (mul_le_mul_of_nonneg_right hUpper hy) (by positivity) (by positivity)).trans ?_
    simpa only [pow_succ, y,mul_assoc,mul_comm,mul_left_comm] using hsmall
  have hPow : (1+v*y)^l≤Real.exp 1 := by
    have h₁ := pow_le_pow_left₀ (show 0≤1+v*y by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (v*y)) l
    have h₂ : Real.exp (v*y)^l≤Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hScale
    exact h₁.trans h₂
  refine (sum_crossoverBulkRectangularSectorWeights_le a d hv hy).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hv) hUpper _) hPow
    (pow_nonneg (show 0≤1+v*y by positivity) _) (by positivity))

end NHBandPoisson
