module

public import NHBandPoisson.PoissonSwitchIncrementTrim
public import NHBandPoisson.PoissonSwitchIncrementGaussianLimit

/-! The true count on a trimmed interval is a sum of unit counts.
After normalization the removed endpoint counts have vanishing
variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_poissonSwitchCountRealBetween_eq_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    poissonSwitchCountRealBetween a b =ᵐ[law]
      poissonLineSwitchCountReal b-poissonLineSwitchCountReal a := by
  filter_upwards [ae_poissonLineSwitchCountReal_split ha hab] with p hp
  change poissonLineSwitchCountReal b p = poissonLineSwitchCountReal a p+poissonSwitchCountRealBetween a b p at hp
  change poissonSwitchCountRealBetween a b p = poissonLineSwitchCountReal b p-poissonLineSwitchCountReal a p
  linarith

theorem ae_poissonSwitchCountRealBetween_add {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    poissonSwitchCountRealBetween a c =ᵐ[law]
      poissonSwitchCountRealBetween a b+poissonSwitchCountRealBetween b c := by
  filter_upwards [ae_poissonSwitchCountRealBetween_eq_sub ha hab,
    ae_poissonSwitchCountRealBetween_eq_sub (ha.trans hab) hbc,
    ae_poissonSwitchCountRealBetween_eq_sub ha (hab.trans hbc)] with p hp hq hr
  simp only [Pi.sub_apply] at hp hq hr
  simp only [Pi.add_apply,hp,hq,hr]
  ring

theorem ae_poissonSwitchCountRealBetween_nat_eq_sum_unit {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ p ∂law, ∀ n : ℕ, poissonSwitchCountRealBetween a (a+(n:ℝ)) p =
      ∑ j ∈ Finset.range n, (poissonUnitSwitchCount (a+(j:ℝ)) p:ℝ) := by
  have hStep (n : ℕ) := ae_poissonSwitchCountRealBetween_add ha (show a ≤ a+(n:ℝ) by
    linarith [Nat.cast_nonneg (α:=ℝ) n]) (show a+(n:ℝ) ≤ a+(n:ℝ)+1 by linarith)
  have hUnit (n : ℕ) := ae_poissonUnitSwitchCount_coe (a+(n:ℝ))
  filter_upwards [ae_all_iff.mpr hStep,ae_all_iff.mpr hUnit] with p hSteps hUnits
  intro n
  induction n with
  | zero => simp [poissonSwitchCountRealBetween,poissonLineSwitchCount]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,hSteps n,Finset.sum_range_succ]
    change poissonSwitchCountRealBetween a (a+(n:ℝ)) p+
      (poissonLineSwitchCount (Ioo (a+(n:ℝ)) (a+(n:ℝ)+1)) p).toReal = _
    rw [← hUnits n,ENNReal.toReal_natCast,ih]

def poissonTrimmedSwitchCountScaled (a b r : ℝ) (p : State) : ℝ :=
  (Real.sqrt r)⁻¹*∑ j : Fin (poissonSwitchTrimUnits a b r),
    (poissonUnitSwitchCount (poissonSwitchTrimStart a r+(j.val:ℝ)) p:ℝ)

theorem measurable_poissonTrimmedSwitchCountScaled (a b r : ℝ) :
    Measurable (poissonTrimmedSwitchCountScaled a b r) :=
  (Finset.measurable_fun_sum _ (fun j _ ↦ measurable_real_poissonUnitSwitchCount
    (poissonSwitchTrimStart a r+(j.val:ℝ)))).const_mul _

theorem memLp_poissonTrimmedSwitchCountScaled (a b r : ℝ) :
    MemLp (poissonTrimmedSwitchCountScaled a b r) 2 law := by
  unfold poissonTrimmedSwitchCountScaled
  exact (memLp_finsetSum (Finset.univ : Finset (Fin (poissonSwitchTrimUnits a b r)))
    (fun j _ ↦ memLp_real_poissonUnitSwitchCount (poissonSwitchTrimStart a r+(j.val:ℝ)))).const_mul _

set_option maxHeartbeats 6000000 in
theorem tendsto_variance_poissonSwitchIncrementScaled_sub_trimmed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun r : ℝ ↦ Var[poissonSwitchIncrementScaled a b r-poissonTrimmedSwitchCountScaled a b r;law])
      atTop (𝓝 0) := by
  rcases hab.eq_or_lt with hEq | hlt
  · subst b
    have he (r : ℝ) : poissonSwitchIncrementScaled a a r-poissonTrimmedSwitchCountScaled a a r = 0 := by
      have hk : poissonSwitchTrimUnits a a r = 0 := by
        apply Nat.floor_eq_zero.mpr
        simp only [sub_self,zero_mul,zero_sub]
        linarith [Real.sqrt_nonneg r]
      funext p
      have hSum : (∑ j : Fin (poissonSwitchTrimUnits a a r),
          (poissonUnitSwitchCount (poissonSwitchTrimStart a r+(j.val:ℝ)) p:ℝ)) = 0 := by
        have : IsEmpty (Fin (poissonSwitchTrimUnits a a r)) := hk ▸ inferInstanceAs (IsEmpty (Fin 0))
        simp
      simp [poissonSwitchIncrementScaled,poissonTrimmedSwitchCountScaled,poissonSwitchCountRealBetween,
        poissonLineSwitchCount,hSum]
    simp_rw [he,variance_zero]
    exact tendsto_const_nhds
  obtain ⟨D,hD,hVar⟩ := exists_variance_poissonLineSwitchCountReal_le_affine
  have hBound : Tendsto (fun r : ℝ ↦ 4*D*((Real.sqrt r+4)/r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_sqrt_add_const_div_self 4).const_mul (4*D)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ variance_nonneg _ _) _ hBound
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_poissonSwitchTrim_bounds hlt] with r hr hTrim
  let u := a*r
  let v := b*r
  let c := poissonSwitchTrimStart a r
  let d := c+(poissonSwitchTrimUnits a b r:ℝ)
  have hu : 0 ≤ u := mul_nonneg ha hr.le
  have hUC : u ≤ c := hTrim.1
  have hCD : c ≤ d := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hDV : d ≤ v := hTrim.2.1
  have hC : 0 ≤ c := hu.trans hUC
  have hDistL : c-u+1 = Real.sqrt r+3 := by unfold c u poissonSwitchTrimStart; ring
  have hDistR : v-d+1 ≤ Real.sqrt r+4 := by linarith [hTrim.2.2]
  let F := poissonSwitchCountRealBetween u c
  let G := poissonSwitchCountRealBetween d v
  have hF : MemLp F 2 law := memLp_poissonSwitchCountRealBetween hu hUC
  have hG : MemLp G 2 law := memLp_poissonSwitchCountRealBetween (hC.trans hCD) hDV
  have hVF : Var[F;law] ≤ D*(Real.sqrt r+3) := by
    change Var[poissonSwitchCountRealBetween u c;law] ≤ _
    rw [variance_poissonSwitchCountRealBetween_translate,← hDistL]
    exact hVar _ (sub_nonneg.mpr hUC)
  have hVG : Var[G;law] ≤ D*(Real.sqrt r+4) := by
    change Var[poissonSwitchCountRealBetween d v;law] ≤ _
    rw [variance_poissonSwitchCountRealBetween_translate]
    exact (hVar _ (sub_nonneg.mpr hDV)).trans (mul_le_mul_of_nonneg_left hDistR hD.le)
  have he : poissonSwitchIncrementScaled a b r-poissonTrimmedSwitchCountScaled a b r =ᵐ[law]
      fun p ↦ (Real.sqrt r)⁻¹ * (F+G) p := by
    filter_upwards [ae_poissonSwitchCountRealBetween_add hu hUC (hCD.trans hDV),
      ae_poissonSwitchCountRealBetween_add hC hCD hDV,ae_poissonSwitchCountRealBetween_nat_eq_sum_unit hC]
      with p hu' hc' hCount
    simp only [Pi.add_apply] at hu' hc'
    have hN := hCount (poissonSwitchTrimUnits a b r)
    rw [← Fin.sum_univ_eq_sum_range] at hN
    change (Real.sqrt r)⁻¹ * poissonSwitchCountRealBetween u v p -
      (Real.sqrt r)⁻¹ * (∑ j : Fin (poissonSwitchTrimUnits a b r),
        (poissonUnitSwitchCount (c+(j.val:ℝ)) p:ℝ)) = _
    rw [hu',hc',← hN]
    change (Real.sqrt r)⁻¹ * (F p+(poissonSwitchCountRealBetween c d p+G p)) -
      (Real.sqrt r)⁻¹ * poissonSwitchCountRealBetween c d p = (Real.sqrt r)⁻¹*(F p+G p)
    ring
  rw [variance_congr he,variance_const_mul,inv_pow,Real.sq_sqrt hr.le]
  calc
    _ ≤ r⁻¹*(2*(Var[F;law]+Var[G;law])) :=
      mul_le_mul_of_nonneg_left (variance_add_le_two_mul_add hF hG) (inv_nonneg.mpr hr.le)
    _ ≤ r⁻¹*(4*D*(Real.sqrt r+4)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
      linarith
    _ = _ := by rw [div_eq_mul_inv]; ring

end NHBandPoisson.PlanarPoissonSample
