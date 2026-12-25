module

public import NHBandPoisson.PoissonSwitchVarianceRate

/-! A bounded residual window transfers the same variance rate
from integer lengths to all real lengths. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace NHBandPoisson

theorem abs_covariance_le_scaled_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {c : ℝ} (hc : 0 < c) :
    2*|cov[X,Y;μ]| ≤ c*Var[X;μ]+Var[Y;μ]/c := by
  let Z := fun p ↦ c*X p
  have hZ : MemLp Z 2 μ := hX.const_mul c
  have hPlus : 0 ≤ Var[Z+Y;μ] := variance_nonneg _ _
  have hMinus : 0 ≤ Var[Z-Y;μ] := variance_nonneg _ _
  rw [variance_add hZ hY] at hPlus
  rw [variance_sub hZ hY] at hMinus
  have hV : Var[Z;μ] = c^2*Var[X;μ] := variance_const_mul c X μ
  have hC : cov[Z,Y;μ] = c*cov[X,Y;μ] := covariance_const_mul_left c
  rw [hV,hC] at hPlus hMinus
  have hA : |2*c*cov[X,Y;μ]| ≤ c^2*Var[X;μ]+Var[Y;μ] :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hc.le)] at hA
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    c*(2*|cov[X,Y;μ]|) = 2*c*|cov[X,Y;μ]| := by ring
    _ ≤ c^2*Var[X;μ]+Var[Y;μ] := hA
    _ = c*(c*Var[X;μ]+Var[Y;μ]/c) := by field_simp

namespace PlanarPoissonSample

def poissonSwitchCountRealBetween (a b : ℝ) (p : State) : ℝ :=
  (poissonLineSwitchCount (Ioo a b) p).toReal

theorem measurable_poissonSwitchCountRealBetween (a b : ℝ) :
    Measurable (poissonSwitchCountRealBetween a b) :=
  (measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal

theorem ae_poissonLineSwitchCountReal_split {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
    poissonLineSwitchCountReal r =ᵐ[law]
      poissonLineSwitchCountReal a + poissonSwitchCountRealBetween a r := by
  filter_upwards [ae_poissonLineSwitchCount_singleton_zero a,ae_poissonLineSwitchCount_singleton_zero r]
    with p hA hR
  let M := (poissonLineSwitchObservation p).measure
  have hOpen (x y : ℝ) (hy : M {y} = 0) : M (Ioc x y) = M (Ioo x y) := by
    by_cases h : x < y
    · rw [← Ioo_union_right h,measure_union (by simp) (measurableSet_singleton _),hy,add_zero]
    · rw [Ioc_eq_Ioo_same_iff.mpr h]
  have hS : M (Ioo 0 r) = M (Ioo 0 a)+M (Ioo a r) := by
    rw [← hOpen 0 r hR,← Ioc_union_Ioc_eq_Ioc ha har,
      measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,hOpen 0 a hA,hOpen a r hR]
  have hFin (x y : ℝ) : M (Ioo x y) ≠ ∞ :=
    ((measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)).ne
  change (M (Ioo 0 r)).toReal = (M (Ioo 0 a)).toReal+(M (Ioo a r)).toReal
  rw [hS,ENNReal.toReal_add (hFin _ _) (hFin _ _)]

theorem ae_poissonSwitchCountRealBetween_le_unit (a b : ℝ) (hb : b ≤ a+1) :
    ∀ᵐ p ∂law, poissonSwitchCountRealBetween a b p ≤ (poissonUnitSwitchCount a p:ℝ) := by
  filter_upwards [ae_poissonUnitSwitchCount_coe a] with p h
  have hFin : poissonLineSwitchCount (Ioo a (a+1)) p ≠ ∞ := by
    rw [← h]
    exact ENNReal.natCast_ne_top _
  have hLe : poissonLineSwitchCount (Ioo a b) p ≤ poissonLineSwitchCount (Ioo a (a+1)) p :=
    measure_mono (Ioo_subset_Ioo_right hb)
  have he := ENNReal.toReal_mono hFin hLe
  rwa [← h,ENNReal.toReal_natCast] at he

theorem memLp_poissonSwitchCountRealBetween_of_le_unit {a b : ℝ} (hb : b ≤ a+1) :
    MemLp (poissonSwitchCountRealBetween a b) 2 law := by
  apply (memLp_real_poissonUnitSwitchCount a).mono' (measurable_poissonSwitchCountRealBetween a b).aestronglyMeasurable
  filter_upwards [ae_poissonSwitchCountRealBetween_le_unit a b hb] with p hp
  have hP : 0 ≤ poissonSwitchCountRealBetween a b p := ENNReal.toReal_nonneg
  rwa [Real.norm_of_nonneg hP]

private theorem integral_poissonUnitSwitchCount_sq_translate (a : ℝ) :
    (∫ p,(poissonUnitSwitchCount a p:ℝ)^2 ∂law) = ∫ p,(poissonUnitSwitchCount 0 p:ℝ)^2 ∂law := by
  let f (n : ℕ) : ℝ := (n:ℝ)^2
  have hf : Measurable f := Measurable.of_discrete
  change (∫ p,f (poissonUnitSwitchCount a p) ∂law) = ∫ p,f (poissonUnitSwitchCount 0 p) ∂law
  rw [← integral_map (measurable_poissonUnitSwitchCount a).aemeasurable hf.aestronglyMeasurable,
    map_law_poissonUnitSwitchCount,← map_law_poissonUnitSwitchCount 0,
    integral_map (measurable_poissonUnitSwitchCount 0).aemeasurable hf.aestronglyMeasurable]

theorem variance_poissonSwitchCountRealBetween_le_unit_secondMoment {a b : ℝ} (hb : b ≤ a+1) :
    Var[poissonSwitchCountRealBetween a b;law] ≤ ∫ p,(poissonUnitSwitchCount 0 p:ℝ)^2 ∂law := by
  have hY := memLp_poissonSwitchCountRealBetween_of_le_unit hb
  rw [variance_eq_sub hY,← integral_poissonUnitSwitchCount_sq_translate a]
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply integral_mono_ae
    ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY)
    ((memLp_two_iff_integrable_sq (measurable_real_poissonUnitSwitchCount a).aestronglyMeasurable).mp
      (memLp_real_poissonUnitSwitchCount a))
  filter_upwards [ae_poissonSwitchCountRealBetween_le_unit a b hb] with p hp
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hp 2

theorem tendsto_natFloor_div_self_real :
    Tendsto (fun r : ℝ ↦ (⌊r⌋₊:ℝ)/r) atTop (𝓝 1) := by
  have hInv : Tendsto (fun r : ℝ ↦ 1/r) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0))
  have hLow := (tendsto_const_nhds (x := (1:ℝ))).sub hInv
  rw [sub_zero] at hLow
  have hBounds : ∀ᶠ r : ℝ in atTop, 1-1/r ≤ (⌊r⌋₊:ℝ)/r ∧ (⌊r⌋₊:ℝ)/r ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have h := Nat.lt_floor_add_one r
    constructor
    · rw [show (1:ℝ)-1/r = (r-1)/r by rw [sub_div,div_self hr.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    · exact (div_le_one hr).mpr (Nat.floor_le hr.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds
    (hBounds.mono fun _ h ↦ h.1) (hBounds.mono fun _ h ↦ h.2)

set_option maxHeartbeats 10000000 in
theorem tendsto_poissonLineSwitchCountReal_varianceRate :
    Tendsto (fun r : ℝ ↦ Var[poissonLineSwitchCountReal r;law]/r) atTop (𝓝 poissonSwitchVarianceRate) := by
  obtain ⟨D,hD,hVar⟩ := exists_poissonLineSwitchCountReal_variance_le_nat
  let K := ∫ p,(poissonUnitSwitchCount 0 p:ℝ)^2 ∂law
  have hK : 0 ≤ K := integral_nonneg (fun _ ↦ sq_nonneg _)
  let V (r : ℝ) := Var[poissonLineSwitchCountReal r;law]
  let n (r : ℝ) := ⌊r⌋₊
  have hNat : Tendsto (fun r : ℝ ↦ V (n r)/r) atTop (𝓝 poissonSwitchVarianceRate) := by
    have h := (tendsto_poissonLineSwitchCountReal_varianceRate_nat.comp tendsto_nat_floor_atTop).mul
      tendsto_natFloor_div_self_real
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have hN : 0 < (n r:ℝ) := by
      have h₁ : 1 ≤ n r := Nat.le_floor (by simpa only [Nat.cast_one] using hr)
      exact_mod_cast (zero_lt_one.trans_le h₁)
    change (V (n r)/(n r:ℝ))*((n r:ℝ)/r) = V (n r)/r
    field_simp [hN.ne']
  have hError : ∀ᶠ r : ℝ in atTop, |V r/r-V (n r)/r| ≤ K/r+(D+K)/Real.sqrt r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    let a := (n r:ℝ)
    let X := poissonLineSwitchCountReal a
    let Y := poissonSwitchCountRealBetween a r
    have ha : a ≤ r := Nat.floor_le hr.le
    have hR : r ≤ a+1 := (Nat.lt_floor_add_one r).le
    have hX : MemLp X 2 law := memLp_poissonLineSwitchCountReal_nat _
    have hY : MemLp Y 2 law := memLp_poissonSwitchCountRealBetween_of_le_unit hR
    have hV : V r = Var[X;law]+Var[Y;law]+2*cov[X,Y;law] := by
      change Var[poissonLineSwitchCountReal r;law] = _
      rw [variance_congr (ae_poissonLineSwitchCountReal_split (Nat.cast_nonneg _) ha)]
      change Var[X+Y;law] = _
      rw [variance_add hX hY]
      ring
    have hYK : Var[Y;law] ≤ K := variance_poissonSwitchCountRealBetween_le_unit_secondMoment hR
    have hXD : Var[X;law] ≤ r*D :=
      (hVar (n r)).trans (mul_le_mul_of_nonneg_right ha hD.le)
    let c := 1/Real.sqrt r
    have hc : 0 < c := one_div_pos.mpr (Real.sqrt_pos.2 hr)
    have hRoot : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
    have hVdiff : |V r-V a| ≤ K+c*(r*D)+K/c := by
      change |V r-Var[X;law]| ≤ _
      rw [hV]
      have hS : Var[X;law]+Var[Y;law]+2*cov[X,Y;law]-Var[X;law] =
          Var[Y;law]+2*cov[X,Y;law] := by ring
      rw [hS]
      have hC := (abs_covariance_le_scaled_variance hX hY hc).trans
        (add_le_add (mul_le_mul_of_nonneg_left hXD hc.le) (div_le_div_of_nonneg_right hYK hc.le))
      have hAbs := abs_add_le (Var[Y;law]) (2*cov[X,Y;law])
      rw [abs_of_nonneg (variance_nonneg _ _),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hAbs
      exact hAbs.trans (by linarith)
    have hE : (K+c*(r*D)+K/c)/r = K/r+(D+K)/Real.sqrt r := by
      dsimp [c]
      field_simp [hr.ne',hRoot.ne']
      nlinarith [Real.sq_sqrt hr.le]
    rw [← sub_div,abs_div,abs_of_pos hr]
    exact (div_le_div_of_nonneg_right hVdiff hr.le).trans_eq hE
  have hInv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hZero : Tendsto (fun r : ℝ ↦ K/r+(D+K)/Real.sqrt r) atTop (𝓝 0) := by
    have h := (hInv.const_mul K).add ((hInv.comp Real.tendsto_sqrt_atTop).const_mul (D+K))
    simpa only [mul_zero,add_zero,Function.comp_apply,← div_eq_mul_inv] using h
  have hDist : Tendsto (fun r : ℝ ↦ V r/r-V (n r)/r) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    rw [show (fun r : ℝ ↦ ‖V r/r-V (n r)/r‖) = fun r ↦ |V r/r-V (n r)/r| from
      funext fun _ ↦ Real.norm_eq_abs _]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hError
  have h := hDist.add hNat
  rw [zero_add] at h
  exact h.congr fun _ ↦ sub_add_cancel _ _

end PlanarPoissonSample

end NHBandPoisson
