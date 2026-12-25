module

public import NHBandPoisson.UnitDyadicPathTightness

/-! The dyadic fourth-moment estimate gives a uniform inverse-fourth
tail for the path supremum. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace NHBandPoisson

theorem exists_measureReal_norm_gt_le_of_fourth_bound {J : Type*}
    (P : J → ProbabilityMeasure C(unitInterval, ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hZero : ∀ n, ∀ᵐ f ∂(P n : Measure C(unitInterval, ℝ)), f 0 = 0)
    (hStep : ∀ n (s t : unitInterval),
      Integrable (fun f ↦ dist (f s) (f t)^4) (P n : Measure C(unitInterval, ℝ)) ∧
      (∫ f, dist (f s) (f t)^4 ∂(P n : Measure C(unitInterval, ℝ))) ≤ B*dist s t ^2) :
    ∃ K ≥ (0:ℝ), ∀ n x, 0 < x →
      (P n : Measure C(unitInterval, ℝ)).real {f | x < ‖f‖} ≤ K/x^4 := by
  let q : ℝ := 9/10
  have hq : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hq₄ : 1 < 2*q^4 := by norm_num [q]
  let r := (2*q^4)⁻¹
  have hr : r < 1 := inv_lt_one_of_one_lt₀ hq₄
  let K := B*(21:ℝ)^4/(1-r)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hB (by norm_num)) (sub_nonneg.mpr hr.le)
  refine ⟨K,hK,fun n x hx ↦ ?_⟩
  let C := x/21
  have hC : 0 < C := by unfold C; positivity
  have hxC : C*21 = x := by unfold C; ring
  have hNorm {f : C(unitInterval, ℝ)} (hf : f ∈ unitDyadicPathSet q C) : ‖f‖ ≤ x := by
    apply (f.norm_le hx.le).mpr
    intro t
    have ht : dist t (0:unitInterval) ≤ ((2:ℝ)^0)⁻¹ := by
      change |(t:ℝ)-0| ≤ _
      rw [sub_zero,abs_of_nonneg t.2.1,pow_zero,inv_one]
      exact t.2.2
    have h := dist_le_of_mem_unitDyadicPathSet hq.le hq₁ hC.le hf 0 ht
    rw [hf.1,Real.dist_eq,sub_zero,pow_zero,mul_one,
      show 1+2/(1-q) = (21:ℝ) by norm_num [q],hxC] at h
    exact h
  have h := measure_unitDyadicPathSet_compl_le (hZero n) hB hC hq hq₄ (hStep n)
  change (P n : Measure C(unitInterval, ℝ)) (unitDyadicPathSet q C)ᶜ ≤
    ENNReal.ofReal ((B/C^4)/(1-r)) at h
  have h₀ : 0 ≤ (B/C^4)/(1-r) := div_nonneg (div_nonneg hB (by positivity)) (sub_nonneg.mpr hr.le)
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal h₀] at hR
  refine (measureReal_mono (fun _ hf hMem ↦ (lt_of_lt_of_le hf (hNorm hMem)).false)).trans (hR.trans_eq ?_)
  change (B/(x/21)^4)/(1-r) = (B*(21:ℝ)^4/(1-r))/x^4
  ring

end NHBandPoisson
