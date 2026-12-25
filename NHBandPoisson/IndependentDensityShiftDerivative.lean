module

public import NHBandPoisson.IndependentDensityShift
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Independent translation preserves a bounded Lipschitz derivative.
It also smooths a jump when the translating law has a continuous density. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Interval NNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Y : Ω → ℝ}

theorem hasDerivAt_integral_shift_of_lipschitz [IsFiniteMeasure μ]
    (hY : Measurable Y) {g D : ℝ → ℝ} (hg : Measurable g) (hD : Measurable D)
    {L : ℝ≥0} (hL : LipschitzWith L g) (t : ℝ)
    (hI : Integrable (fun ω ↦ g (t-Y ω)) μ)
    (hDiff : ∀ᵐ ω ∂μ, HasDerivAt g (D (t-Y ω)) (t-Y ω)) :
    HasDerivAt (fun s ↦ ∫ ω, g (s-Y ω) ∂μ) (∫ ω, D (t-Y ω) ∂μ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (s := univ)
    (F := fun s ω ↦ g (s-Y ω)) (F' := fun ω ↦ D (t-Y ω))
    (bound := fun _ ↦ (L : ℝ))
    (univ_mem : univ ∈ 𝓝 t)
    (Eventually.of_forall fun s ↦ (hg.comp (measurable_const.sub hY)).aestronglyMeasurable)
    hI (hD.comp (measurable_const.sub hY)).aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · apply ae_of_all
    intro ω
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hL.dist_le_mul (x-Y ω) (y-Y ω)
    simpa only [Real.coe_nnabs, abs_of_nonneg L.coe_nonneg, Real.dist_eq,
      sub_sub_sub_cancel_right] using h
  · filter_upwards [hDiff] with ω hd
    have h := hd.comp t ((hasDerivAt_id' t).sub_const (Y ω))
    simpa only [Function.comp_def, mul_one] using h

variable [IsProbabilityMeasure μ]

theorem measure_map_singleton_eq_zero_of_interval_concentration
    (hY : Measurable Y) {B : ℝ} (hB : 0 ≤ B)
    (hConc : ∀ x ε : ℝ, 0 ≤ ε → μ.map Y (Ioc x (x+ε)) ≤ ENNReal.ofReal (B*ε))
    (t : ℝ) :
    μ.map Y {t} = 0 := by
  let ν := μ.map Y
  have hν : IsProbabilityMeasure ν :=
    ⟨by change (μ.map Y) univ = 1; rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hBnd (ε : ℝ) (hε : 0 < ε) : ν.real {t} ≤ B*ε := by
    have h := hConc (t-ε) ε hε.le
    rw [sub_add_cancel] at h
    have hsub : ({t}:Set ℝ) ⊆ Ioc (t-ε) t := singleton_subset_iff.mpr ⟨sub_lt_self _ hε, le_rfl⟩
    exact (measureReal_mono hsub).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hB hε.le)))
  have hz : ν.real {t} = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    by_contra! h
    have hB₁ : 0 < B+1 := by linarith
    let ε := ν.real {t}/(B+1)
    have hε : 0 < ε := div_pos h hB₁
    have hb := hBnd ε hε
    have he : (B+1)*ε = ν.real {t} := by unfold ε; field_simp
    linarith
  exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top ν {t})

theorem hasDerivAt_cdf_of_tail_integral {A : Measure ℝ} {ρ : ℝ → ℝ}
    (hρ : Continuous ρ)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, ρ t) (t : ℝ) :
    HasDerivAt (fun s ↦ 1-A.real (Ioi s)) (ρ t) t := by
  let c := 1-A.real (Ioi t)
  have h := intervalIntegral.integral_hasDerivAt_right
    (a := t) (b := t) (hρ.intervalIntegrable _ _) hρ.stronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt
  refine (h.const_add c).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change 1-A.real (Ioi s) = c + ∫ x in t..s, ρ x
  rw [← hTail t s]
  unfold c
  ring

theorem hasDerivAt_integral_shift_with_jump
    (hY : Measurable Y) {g h D ρ : ℝ → ℝ} {C H : ℝ} {L : ℝ≥0}
    (hG : ∀ t, g t = (Ici (0:ℝ)).indicator (fun _ ↦ C) t + h t)
    (hH : LipschitzWith L h) (hBound : ∀ t, |h t| ≤ H) (hD : Measurable D)
    (hDiff : ∀ t ≠ 0, HasDerivAt h (-(D t)) t) (hAtom : ∀ t, μ.map Y {t} = 0)
    (hρ : Continuous ρ)
    (hTail : ∀ a b, (μ.map Y).real (Ioi a)-(μ.map Y).real (Ioi b) = ∫ t in a..b, ρ t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ ω, g (s-Y ω) ∂μ) (C*ρ t - ∫ ω, D (t-Y ω) ∂μ) t := by
  let A := μ.map Y
  let F (s : ℝ) := 1 - A.real (Ioi s)
  let J (s : ℝ) := ∫ ω, h (s-Y ω) ∂μ
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hJ (s : ℝ) : Integrable (fun ω ↦ h (s-Y ω)) μ :=
    Integrable.of_bound (hH.continuous.measurable.comp (measurable_const.sub hY)).aestronglyMeasurable H
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hBound _)
  have hF : HasDerivAt F (ρ t) t := hasDerivAt_cdf_of_tail_integral hρ hTail t
  have hJ' : HasDerivAt J (-(∫ ω, D (t-Y ω) ∂μ)) t := by
    have hae : ∀ᵐ ω ∂μ, t-Y ω ≠ 0 := by
      rw [ae_iff]
      have he : {ω | ¬t-Y ω ≠ 0} = Y ⁻¹' ({t}:Set ℝ) := by
        ext ω
        simp [sub_eq_zero, eq_comm]
      rw [he, ← Measure.map_apply hY (measurableSet_singleton t)]
      exact hAtom t
    have h := hasDerivAt_integral_shift_of_lipschitz hY hH.continuous.measurable hD.neg hH t
      (hJ t) (hae.mono fun ω hω ↦ hDiff _ hω)
    simp only [Pi.neg_apply, integral_neg] at h
    exact h
  have hEq (s : ℝ) :
      (∫ ω, g (s-Y ω) ∂μ) = C*F s+J s := by
    let E := Y ⁻¹' Iic s
    have hE : MeasurableSet E := hY measurableSet_Iic
    have hInd (ω : Ω) : (Ici (0:ℝ)).indicator (fun _ ↦ C) (s-Y ω) =
        E.indicator (fun _ ↦ C) ω := by
      have he : s-Y ω ∈ Ici (0:ℝ) ↔ ω ∈ E := sub_nonneg
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, indicator_of_mem (he.mpr hω)]
      · rw [indicator_of_notMem hω, indicator_of_notMem (fun h ↦ hω (he.mp h))]
    have hProb : μ.real E = F s := by
      change μ.real (Y ⁻¹' Iic s) = 1-(μ.map Y).real (Ioi s)
      rw [← map_measureReal_apply hY measurableSet_Iic]
      change A.real (Iic s) = 1-A.real (Ioi s)
      rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    simp_rw [hG, hInd]
    rw [integral_add ((integrable_const C).indicator hE) (hJ s),
      integral_indicator_const _ hE, hProb, smul_eq_mul]
    unfold J
    ring
  have hd := (hF.const_mul C).add hJ'
  rw [sub_eq_add_neg]
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hEq)

theorem abs_integral_shift_sub_le_of_abs_bound
    (hY : Measurable Y) {D : ℝ → ℝ} (hD : Measurable D) {K C : ℝ}
    (hB : ∀ t, |D t| ≤ C) (hL : ∀ s t, |D s-D t| ≤ K*|s-t|) (a b : ℝ) :
    |(∫ ω, D (a-Y ω) ∂μ)-(∫ ω, D (b-Y ω) ∂μ)| ≤ K*|a-b| := by
  have hI (t : ℝ) : Integrable (fun ω ↦ D (t-Y ω)) μ :=
    Integrable.of_bound (hD.comp (measurable_const.sub hY)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB _)
  rw [← integral_sub (hI a) (hI b)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ω : Ω, K*|a-b| ∂μ := by
      refine integral_mono ((hI a).sub (hI b)).abs (integrable_const _) fun ω ↦ ?_
      have h := hL (a-Y ω) (b-Y ω)
      rwa [show (a-Y ω)-(b-Y ω)=a-b by ring] at h
    _ = _ := by simp

end NHBandPoisson
