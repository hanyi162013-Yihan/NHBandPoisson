module

public import NHBandPoisson.GinibreHeatLocalPositive
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The logarithm of the heat density relative to its Euclidean
leading term is bounded by time plus squared principal angle size. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem ginibreHeat_abs_log_le {r : ℝ} (hr : |r-1|≤1/2) : |Real.log r|≤2*|r-1| := by
  have he : |1-r|=|r-1| := abs_sub_comm _ _
  have h : |1-r|<1 := by rw [he]; linarith
  have hh := Real.abs_log_sub_add_sum_range_le h 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,zero_add, pow_one,
    sub_sub_cancel,he] at hh
  refine hh.trans ((div_le_iff₀ (by linarith : 0<1-|r-1|)).mpr ?_)
  nlinarith [mul_nonneg (abs_nonneg (r-1)) (sub_nonneg.mpr hr)]

theorem exists_ginibreHeatAngleReadout_log_relative (k : ℕ) :
    ∃ t₀ C : ℝ, 0<t₀ ∧ 0<C ∧ ∀ (t : ℝ) (θ : Fin k → ℝ), 0<t → t≤t₀ →
      (∀ i, |θ i|<ginibreHeatChartRadius k) →
      let R := (ginibreHeatAngleReadout t θ).re/
        (ginibreHeatGaussianPrefactor k t*ginibreHeatDiagonalGaussian t θ)
      0<R ∧ |Real.log R|≤C*(t+∑ i : Fin k, (θ i)^2) := by
  obtain ⟨B,hB,hRel⟩ := exists_norm_ginibreHeatAngleReadout_relative k
  let E := ginibreWeylZeroEnergy k
  let P := (Fintype.card (FlagLowerEntry k):ℝ)
  let T := min 1 (4*B)⁻¹
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  refine ⟨T,4*B+E/2+P,lt_min zero_lt_one (by positivity),by positivity,?_⟩
  intro t θ ht htT hθ
  let V := ∑ i : Fin k, (θ i)^2
  let δ := min (ginibreHeatChartRadius k) (Real.sqrt V)
  let s := ginibreUnitaryWrapSinc θ
  let G := ginibreHeatDiagonalGaussian t θ
  let Q := ginibreHeatGaussianPrefactor k t*G
  let R := (ginibreHeatAngleReadout t θ).re/Q
  let ρ := s*(ginibreHeatAngleReadout t θ).re/(Q*Real.exp (t*E/2))
  have hV : 0≤V := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hδ : 0≤δ := le_min (ginibreHeatChartRadius_pos k).le (Real.sqrt_nonneg _)
  have hδ₁ : δ≤1/2 := (min_le_left _ _).trans
    ((ginibreHeatChartRadius_lt k).le.trans (ginibreHeatCauchyRadius_le_half k))
  have hθδ (i : Fin k) : |θ i|≤δ := by
    apply le_min (hθ i).le
    refine (Real.le_sqrt (abs_nonneg _) hV).mpr ?_
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i)
  obtain ⟨hs,hsLo,hsHi⟩ := ginibreUnitaryWrapSinc_neg_log_bounds θ hδ hδ₁ hθδ
  have hδSq : δ^2≤V := (pow_le_pow_left₀ hδ (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hV)
  have hQ : 0<Q := mul_pos (ginibreHeatGaussianPrefactor_pos k t ht) (Real.exp_pos _)
  have hK : (((ginibreHeatAngleReadout t θ).re:ℝ):ℂ)=ginibreHeatAngleReadout t θ :=
    ofReal_ginibreUnitaryHeatReal k t ht _
  have hBnd : t*(4*B)≤1 := (le_div_iff₀ (show 0<4*B by positivity)).mp
    (by simpa only [one_div] using htT.trans (min_le_right (1:ℝ) (4*B)⁻¹))
  have hSmall : B*Real.exp (-1/(2*t))≤1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (ginibreHeat_exp_small_le t ht) hB.le]
  have hr : |ρ-1|≤B*Real.exp (-1/(2*t)) := by
    have h := hRel t θ ht (htT.trans (min_le_left _ _)) hθ
    rw [← hK,← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at h
    convert h using 3
    unfold ρ Q ginibreHeatAnglePrefactor E G s
    ring
  have hρ : 0<ρ := by linarith [(abs_le.mp (hr.trans hSmall)).1]
  have hExp : 0<Real.exp (t*E/2) := Real.exp_pos _
  have hR : R=ρ*Real.exp (t*E/2)/s := by
    dsimp only [R,ρ]
    field_simp [hQ.ne',hExp.ne',show s≠0 from hs.ne']
  change 0<R ∧ |Real.log R|≤_
  refine ⟨by rw [hR]; positivity,?_⟩
  rw [hR,Real.log_div (by positivity) hs.ne',Real.log_mul hρ.ne' hExp.ne',Real.log_exp,sub_eq_add_neg]
  have hLog := (ginibreHeat_abs_log_le (hr.trans hSmall)).trans
    (mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left (ginibreHeat_exp_small_le t ht) hB.le))
      zero_le_two)
  have hP : 0≤P := Nat.cast_nonneg _
  have hAbsS : |-Real.log s|≤P*V := by
    rw [abs_of_nonneg hsLo]
    exact hsHi.trans (mul_le_mul_of_nonneg_left hδSq hP)
  calc
    _ ≤ |Real.log ρ|+|t*E/2|+|-Real.log s| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (4*B+E/2)*t+P*V := by
      rw [abs_of_nonneg (by positivity : 0≤t*E/2)]
      linarith
    _ ≤ _ := by nlinarith [mul_nonneg hV hE, mul_nonneg hV hB.le,
      mul_nonneg ht.le hP]

end NHBandPoisson
