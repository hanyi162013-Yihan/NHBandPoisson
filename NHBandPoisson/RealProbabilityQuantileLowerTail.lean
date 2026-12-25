module

public import NHBandPoisson.RealProbabilityQuantile
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.DSlope

/-! A positive lower tail with an exponential prefactor gives
an additive logarithmic asymptotic for the reciprocal quantile. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem cdf_realProbabilityQuantile_of_continuous {μ : Measure ℝ}
    (hC : Continuous (cdf μ : ℝ → ℝ)) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    cdf μ (realProbabilityQuantile μ u) = u := by
  let q := realProbabilityQuantile μ u
  refine le_antisymm ?_ ((realProbabilityQuantile_le_iff μ hu).mp le_rfl)
  have hL : Tendsto (cdf μ : ℝ → ℝ) (𝓝[<] q) (𝓝 (cdf μ q)) :=
    hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hL ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ((realProbabilityQuantile_gt_iff μ hu).mp (show x < q from hx)).le

theorem cdf_zero_of_ae_nonneg_of_no_atom_at_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hAtom : μ {0} = 0) : cdf μ 0 = 0 := by
  have he : Iic (0:ℝ) =ᵐ[μ] ({0} : Set ℝ) := by
    filter_upwards [hNonneg] with x hx
    apply propext
    simp only [mem_Iic,mem_singleton_iff]
    exact ⟨fun hh ↦ le_antisymm hh hx,fun hh ↦ hh.le⟩
  rw [cdf_eq_real,measureReal_def,measure_congr he,hAtom]
  rfl

theorem tendsto_realProbabilityQuantile_nhdsGT_zero {μ : Measure ℝ}
    (hZero : cdf μ 0 = 0) (hPos : ∀ x > 0, 0 < cdf μ x) :
    Tendsto (realProbabilityQuantile μ) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  intro V hV
  obtain ⟨ε,hε,hSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  have hHalf := half_pos hε
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min 1 (cdf μ (ε/2)),
    lt_min zero_lt_one (hPos (ε/2) hHalf),fun u hu ↦ hSub ?_⟩
  have hu₁ : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩
  have hLo : 0 < realProbabilityQuantile μ u :=
    (realProbabilityQuantile_gt_iff μ hu₁).mpr (by rw [hZero]; exact hu.1)
  have hHi : realProbabilityQuantile μ u ≤ ε/2 :=
    (realProbabilityQuantile_le_iff μ hu₁).mpr (hu.2.trans_le (min_le_right _ _)).le
  exact ⟨hLo,hHi.trans_lt (half_lt_self hε)⟩

theorem tendsto_reciprocal_quantile_add_log_of_smallTailPrefactor {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {β C : ℝ} (hC : 0 < C) (hCont : Continuous (cdf μ : ℝ → ℝ))
    (hZero : cdf μ 0 = 0) (hPos : ∀ x > 0, 0 < cdf μ x)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ)) (𝓝 C)) :
    Tendsto (fun u : ℝ ↦ β/realProbabilityQuantile μ u+Real.log u) (𝓝[>] (0:ℝ)) (𝓝 (Real.log C)) := by
  let q := realProbabilityQuantile μ
  have hq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_realProbabilityQuantile_nhdsGT_zero hZero hPos
  have h := (Real.continuousAt_log hC.ne').tendsto.comp (hTail.comp hq)
  have hu : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), u ∈ Ioo (0:ℝ) 1 :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1,zero_lt_one,Subset.rfl⟩
  refine h.congr' ?_
  filter_upwards [hu] with u hu
  change Real.log (Real.exp (β/q u)*μ.real (Iic (q u))) = β/q u+Real.log u
  rw [← cdf_eq_real,show cdf μ (q u) = u from cdf_realProbabilityQuantile_of_continuous hCont hu,
    Real.log_mul (Real.exp_pos _).ne' hu.1.ne',Real.log_exp]


private theorem tendsto_log_slope_of_tendsto_slope {H : ℝ → ℝ} {C κ : ℝ} (hC : 0 < C)
    (hH : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x ↦ (H x-C)/x) (𝓝[>] (0:ℝ)) (𝓝 κ)) :
    Tendsto (fun x ↦ (Real.log (H x)-Real.log C)/x) (𝓝[>] (0:ℝ)) (𝓝 (κ/C)) := by
  have hLog : Tendsto (dslope Real.log C) (𝓝 C) (𝓝 (C⁻¹)) := by
    have h : ContinuousAt (dslope Real.log C) C :=
      continuousAt_dslope_same.mpr (Real.hasDerivAt_log hC.ne').differentiableAt
    simpa only [dslope_same,(Real.hasDerivAt_log hC.ne').deriv] using h.tendsto
  have h := (hLog.comp hH).mul hSlope
  rw [show C⁻¹*κ = κ/C by rw [div_eq_mul_inv,mul_comm]] at h
  refine h.congr fun x ↦ ?_
  have he := sub_smul_dslope Real.log C (H x)
  change (H x-C)*dslope Real.log C (H x) = _ at he
  change dslope Real.log C (H x)*((H x-C)/x) = _
  rw [← he]
  ring

set_option maxHeartbeats 3700000 in
theorem tendsto_quantile_cubic_log_correction_of_smallTail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β C κ : ℝ} (hC : 0 < C) (hCont : Continuous (cdf μ : ℝ → ℝ))
    (hZero : cdf μ 0 = 0) (hPos : ∀ x > 0, 0 < cdf μ x)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*μ.real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ)) :
    Tendsto (fun u : ℝ ↦ (realProbabilityQuantile μ u-β/Real.log (C/u))*(Real.log (C/u))^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(κ/C)*β^2)) := by
  let q := realProbabilityQuantile μ
  let L (u : ℝ) := Real.log (C/u)
  let D (u : ℝ) := β/q u-L u
  have hq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_realProbabilityQuantile_nhdsGT_zero hZero hPos
  have hqR : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 0) := hq.mono_right nhdsWithin_le_nhds
  have hu : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), u ∈ Ioo 0 (min C 1) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨_,lt_min hC zero_lt_one,Subset.rfl⟩
  have hqP : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0 < q u :=
    hq.eventually (show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin)
  have hD : Tendsto (fun u ↦ D u/q u) (𝓝[>] (0:ℝ)) (𝓝 (κ/C)) := by
    have h := (tendsto_log_slope_of_tendsto_slope hC hTail hSlope).comp hq
    refine h.congr' ?_
    filter_upwards [hu] with u hu
    have hu₁ : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
    change (Real.log (Real.exp (β/q u)*μ.real (Iic (q u)))-Real.log C)/q u = D u/q u
    rw [← cdf_eq_real,show cdf μ (q u) = u from cdf_realProbabilityQuantile_of_continuous hCont hu₁,
      Real.log_mul (Real.exp_pos _).ne' hu.1.ne',Real.log_exp]
    unfold D L
    rw [Real.log_div hC.ne' hu.1.ne']
    ring
  have hQL : Tendsto (fun u ↦ q u*L u) (𝓝[>] (0:ℝ)) (𝓝 β) := by
    have h := (tendsto_const_nhds (x:=β)).sub (hD.mul (hqR.pow 2))
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hqP] with u hqP
    unfold D
    field_simp [hqP.ne']
    ring
  have h := hD.neg.mul (hQL.pow 2)
  refine h.congr' ?_
  filter_upwards [hu,hqP] with u hu hqP
  have hL : 0 < L u := Real.log_pos ((one_lt_div hu.1).mpr (hu.2.trans_le (min_le_left _ _)))
  change -(D u/q u)*(q u*L u)^2 = (q u-β/L u)*(L u)^3
  unfold D
  field_simp [hqP.ne',hL.ne']
  ring

end NHBandPoisson
