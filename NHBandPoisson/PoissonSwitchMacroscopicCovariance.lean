module

public import NHBandPoisson.PoissonSwitchVarianceRealLength

/-! The macroscopic covariance kernel of switch counts is the
variance rate times the common length of nested observation intervals. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem memLp_poissonLineSwitchCountReal {r : ℝ} (hr : 0 ≤ r) :
    MemLp (poissonLineSwitchCountReal r) 2 law := by
  let n := ⌊r⌋₊
  have hN : (n:ℝ) ≤ r := Nat.floor_le hr
  have hR : r ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one r).le
  exact ((memLp_poissonLineSwitchCountReal_nat n).add
    (memLp_poissonSwitchCountRealBetween_of_le_unit hR)).ae_eq
      (ae_poissonLineSwitchCountReal_split (Nat.cast_nonneg n) hN).symm

theorem variance_poissonSwitchCountRealBetween_translate (a b : ℝ) :
    Var[poissonSwitchCountRealBetween a b;law] = Var[poissonLineSwitchCountReal (b-a);law] := by
  let X := poissonLineSwitchCount (Ioo a b)
  let Y := poissonLineSwitchCount (Ioo 0 (b-a))
  have hX : Measurable X := measurable_poissonLineSwitchCount measurableSet_Ioo
  have hY : Measurable Y := measurable_poissonLineSwitchCount measurableSet_Ioo
  have hLaw : law.map X = law.map Y := by
    have h := map_law_poissonLineSwitchCount_Ioo_translate a (b-a)
    rwa [show a+(b-a) = b by ring] at h
  change Var[ENNReal.toReal ∘ X;law] = Var[ENNReal.toReal ∘ Y;law]
  rw [← variance_map ENNReal.measurable_toReal.aemeasurable hX.aemeasurable,
    hLaw,variance_map ENNReal.measurable_toReal.aemeasurable hY.aemeasurable]

theorem two_covariance_poissonLineSwitchCountReal {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    2*cov[poissonLineSwitchCountReal s,poissonLineSwitchCountReal t;law] =
      Var[poissonLineSwitchCountReal s;law]+Var[poissonLineSwitchCountReal t;law]-
      Var[poissonLineSwitchCountReal (t-s);law] := by
  let X := poissonLineSwitchCountReal s
  let Y := poissonLineSwitchCountReal t
  let Z := poissonSwitchCountRealBetween s t
  have hX : MemLp X 2 law := memLp_poissonLineSwitchCountReal hs
  have hY : MemLp Y 2 law := memLp_poissonLineSwitchCountReal (hs.trans hst)
  have hEq : Y-X =ᵐ[law] Z := by
    filter_upwards [ae_poissonLineSwitchCountReal_split hs hst] with p hp
    change Y p = X p+Z p at hp
    change Y p-X p = Z p
    linarith
  have h := variance_sub hY hX
  rw [variance_congr hEq,show Var[Z;law] = Var[poissonLineSwitchCountReal (t-s);law] from
    variance_poissonSwitchCountRealBetween_translate s t,covariance_comm Y X] at h
  change 2*cov[X,Y;law] = Var[X;law]+Var[Y;law]-Var[poissonLineSwitchCountReal (t-s);law]
  linarith

theorem tendsto_variance_poissonLineSwitchCountReal_rescale {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun r : ℝ ↦ Var[poissonLineSwitchCountReal (s*r);law]/r) atTop
      (𝓝 (s*poissonSwitchVarianceRate)) := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    have h0 : poissonLineSwitchCountReal 0 = 0 := by funext p; simp [poissonLineSwitchCountReal,poissonLineSwitchCount]
    simp only [zero_mul,h0,variance_zero,zero_div]
    exact tendsto_const_nhds
  · have hS : Tendsto (fun r : ℝ ↦ s*r) atTop atTop := tendsto_id.const_mul_atTop hp
    have h := (tendsto_poissonLineSwitchCountReal_varianceRate.comp hS).const_mul s
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change s*(Var[poissonLineSwitchCountReal (s*r);law]/(s*r)) =
      Var[poissonLineSwitchCountReal (s*r);law]/r
    field_simp [hp.ne']

private theorem tendsto_covariance_poissonLineSwitchCountReal_rescale_ordered
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun r : ℝ ↦ cov[poissonLineSwitchCountReal (s*r),poissonLineSwitchCountReal (t*r);law]/r)
      atTop (𝓝 (s*poissonSwitchVarianceRate)) := by
  have h := (((tendsto_variance_poissonLineSwitchCountReal_rescale hs).add
    (tendsto_variance_poissonLineSwitchCountReal_rescale (hs.trans hst))).sub
    (tendsto_variance_poissonLineSwitchCountReal_rescale (sub_nonneg.mpr hst))).div_const 2
  rw [show (s*poissonSwitchVarianceRate+t*poissonSwitchVarianceRate-(t-s)*poissonSwitchVarianceRate)/2 =
    s*poissonSwitchVarianceRate by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hEq := two_covariance_poissonLineSwitchCountReal (mul_nonneg hs hr.le)
    (mul_le_mul_of_nonneg_right hst hr.le)
  rw [← sub_mul] at hEq
  change ((Var[poissonLineSwitchCountReal (s*r);law]/r+Var[poissonLineSwitchCountReal (t*r);law]/r-
    Var[poissonLineSwitchCountReal ((t-s)*r);law]/r)/2) =
      cov[poissonLineSwitchCountReal (s*r),poissonLineSwitchCountReal (t*r);law]/r
  rw [← add_div,← sub_div,← hEq]
  ring

theorem tendsto_covariance_poissonLineSwitchCountReal_rescale {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun r : ℝ ↦ cov[poissonLineSwitchCountReal (s*r),poissonLineSwitchCountReal (t*r);law]/r)
      atTop (𝓝 (min s t*poissonSwitchVarianceRate)) := by
  rcases le_total s t with h | h
  · rw [min_eq_left h]
    exact tendsto_covariance_poissonLineSwitchCountReal_rescale_ordered hs h
  · rw [min_eq_right h]
    refine (tendsto_covariance_poissonLineSwitchCountReal_rescale_ordered ht h).congr fun r ↦ ?_
    rw [covariance_comm]

end PlanarPoissonSample

end NHBandPoisson
