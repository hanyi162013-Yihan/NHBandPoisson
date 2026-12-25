module

public import NHBandPoisson.IndependentShiftTailError
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded density can be integrated over an interval to recover
tail differences. Independent addition averages translated densities. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {g : ℝ → ℝ} {C : ℝ}

theorem measureReal_Ioi_sub_Ioi_eq_intervalIntegral_of_withDensity {A : Measure ℝ}
    [IsFiniteMeasure A] (hA : A = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hg : Measurable g) (hg₀ : ∀ t, 0 ≤ g t) (hgC : ∀ t, g t ≤ C) (a b : ℝ) :
    A.real (Ioi a) - A.real (Ioi b) = ∫ t in a..b, g t := by
  have hOrd (s t : ℝ) (hst : s ≤ t) :
      A.real (Ioi s) - A.real (Ioi t) = ∫ x in s..t, g x := by
    rw [← Ioc_union_Ioi_eq_Ioi hst,
      measureReal_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, add_sub_cancel_right,
      intervalIntegral.integral_of_le hst, measureReal_def, hA, withDensity_apply _ measurableSet_Ioc]
    have hI : IntegrableOn g (Ioc s t) := Integrable.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg₀ x)]; exact hgC x)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hg₀), ENNReal.toReal_ofReal]
    exact integral_nonneg hg₀
  rcases le_total a b with hab | hba
  · exact hOrd a b hab
  · rw [← neg_sub, hOrd b a hba, intervalIntegral.integral_symm, neg_neg]

theorem measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hg : Measurable g) (hg₀ : ∀ t, 0 ≤ g t) (hgC : ∀ t, g t ≤ C)
    (hTail : ∀ a b, (μ.map X).real (Ioi a) - (μ.map X).real (Ioi b) = ∫ t in a..b, g t)
    (a b : ℝ) :
    let A := μ.map (fun ω ↦ X ω + Y ω)
    A.real (Ioi a) - A.real (Ioi b) = ∫ t in a..b, ∫ ω, g (t-Y ω) ∂μ := by
  intro A
  let P (a : ℝ) (ω : Ω) := (μ.map X).real (Ioi (a-Y ω))
  have hP (a : ℝ) : Integrable (P a) μ := by
    have hProb : IsProbabilityMeasure (μ.map X) :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hm : Measurable (fun y : ℝ ↦ (μ.map X).real (Ioi (a-y))) :=
      (show Monotone (fun y : ℝ ↦ (μ.map X).real (Ioi (a-y))) from fun y z hyz ↦
        measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left hyz a))).measurable
    refine Integrable.of_bound (hm.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ P a ω from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hEq (u : ℝ) : A.real (Ioi u) = ∫ ω, P u ω ∂μ :=
    measureReal_map_add_Ioi_of_indepFun hX hY hInd u
  rw [hEq, hEq, ← integral_sub (hP a) (hP b)]
  simp_rw [P, hTail, ← intervalIntegral.integral_comp_sub_right]
  let F (p : Ω × ℝ) := g (p.2-Y p.1)
  have hF : Measurable F := hg.comp (measurable_snd.sub (hY.comp measurable_fst))
  have hOrd (s t : ℝ) (hst : s ≤ t) :
      (∫ ω, ∫ x in s..t, g (x-Y ω) ∂volume ∂μ) =
        ∫ x in s..t, ∫ ω, g (x-Y ω) ∂μ := by
    simp only [intervalIntegral.integral_of_le hst]
    have hI : Integrable F (μ.prod (volume.restrict (Ioc s t))) :=
      Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun p ↦ by
        change ‖g (p.2-Y p.1)‖ ≤ C
        rw [Real.norm_of_nonneg (hg₀ _)]
        exact hgC _)
    exact integral_integral_swap hI
  rcases le_total a b with hab | hba
  · exact hOrd a b hab
  · simp_rw [intervalIntegral.integral_symm (a := b) (b := a)]
    rw [integral_neg, hOrd b a hba]

theorem abs_integralShiftDensity_sub_le
    (hY : Measurable Y) (hg : Measurable g) (hg₀ : ∀ t, 0 ≤ g t) (hgC : ∀ t, g t ≤ C)
    (hZero : ∀ t < 0, g t = 0) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ s t, 0 ≤ s → 0 ≤ t → |g s - g t| ≤ L * |s-t|)
    (hConc : ∀ x ε : ℝ, 0 ≤ ε → μ.map Y (Ioc x (x+ε)) ≤ ENNReal.ofReal (B*ε))
    (a b : ℝ) :
    |(∫ ω, g (a-Y ω) ∂μ) - (∫ ω, g (b-Y ω) ∂μ)| ≤ (L + C*B) * |a-b| := by
  have hI (a : ℝ) : Integrable (fun ω ↦ g (a-Y ω)) μ :=
    Integrable.of_bound (hg.comp (measurable_const.sub hY)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg₀ _)]; exact hgC _)
  have hOrd (s t : ℝ) (hst : s ≤ t) :
      |(∫ ω, g (s-Y ω) ∂μ) - (∫ ω, g (t-Y ω) ∂μ)| ≤ (L + C*B) * (t-s) := by
    let E := Y ⁻¹' Ioc s t
    let F (ω : Ω) := L * (t-s) + E.indicator (fun _ ↦ C) ω
    have hE : MeasurableSet E := hY measurableSet_Ioc
    have hF : Integrable F μ := (integrable_const _).add ((integrable_const C).indicator hE)
    have hC : 0 ≤ C := (hg₀ 0).trans (hgC 0)
    have hMass : μ.real E ≤ B * (t-s) := by
      have h := hConc s (t-s) (sub_nonneg.mpr hst)
      rw [add_sub_cancel, Measure.map_apply hY measurableSet_Ioc] at h
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hB (sub_nonneg.mpr hst)))
    rw [← integral_sub (hI s) (hI t)]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ ω, F ω ∂μ := integral_mono ((hI s).sub (hI t)).abs hF fun ω ↦ by
        change |g (s-Y ω)-g (t-Y ω)| ≤ L*(t-s)+E.indicator (fun _ ↦ C) ω
        by_cases hy : Y ω ≤ s
        · have hh := hLip (s-Y ω) (t-Y ω) (sub_nonneg.mpr hy) (sub_nonneg.mpr (hy.trans hst))
          have hNot : ω ∉ E := fun h ↦ (show s < Y ω from h.1).not_ge hy
          rw [indicator_of_notMem hNot, add_zero]
          rw [show (s-Y ω)-(t-Y ω) = s-t by ring, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at hh
          exact hh
        · by_cases hy' : t < Y ω
          · rw [hZero _ (sub_neg.mpr (lt_of_not_ge hy)), hZero _ (sub_neg.mpr hy'),
              sub_self, abs_zero]
            exact add_nonneg (mul_nonneg hL (sub_nonneg.mpr hst))
              (indicator_nonneg (fun _ _ ↦ hC) ω)
          · have hIn : ω ∈ E := ⟨lt_of_not_ge hy, le_of_not_gt hy'⟩
            rw [hZero _ (sub_neg.mpr (lt_of_not_ge hy)), zero_sub, abs_neg,
              abs_of_nonneg (hg₀ _), indicator_of_mem hIn]
            exact (hgC _).trans (le_add_of_nonneg_left (mul_nonneg hL (sub_nonneg.mpr hst)))
      _ = L * (t-s) + μ.real E * C := by
        unfold F
        rw [integral_add (integrable_const _) ((integrable_const C).indicator hE),
          integral_indicator_const _ hE]
        simp [smul_eq_mul]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hMass hC
        nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hOrd a b hab
  · rw [abs_sub_comm (∫ ω, g (a-Y ω) ∂μ) (∫ ω, g (b-Y ω) ∂μ), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hOrd b a hba

theorem measurable_and_bounds_integral_shift
    (hY : Measurable Y) (hg : Measurable g) (hg₀ : ∀ t, 0 ≤ g t) (hgC : ∀ t, g t ≤ C) :
    Measurable (fun t : ℝ ↦ ∫ ω, g (t-Y ω) ∂μ) ∧
      ∀ t, (∫ ω, g (t-Y ω) ∂μ) ∈ Icc 0 C := by
  have hM : Measurable (fun p : ℝ × Ω ↦ g (p.1-Y p.2)) :=
    hg.comp (measurable_fst.sub (hY.comp measurable_snd))
  refine ⟨hM.stronglyMeasurable.integral_prod_right'.measurable, fun t ↦ ⟨integral_nonneg fun ω ↦ hg₀ _, ?_⟩⟩
  have hI : Integrable (fun ω ↦ g (t-Y ω)) μ :=
    Integrable.of_bound (hg.comp (measurable_const.sub hY)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg₀ _)]; exact hgC _)
  exact (integral_mono hI (integrable_const C) fun _ ↦ hgC _).trans_eq (by simp)

theorem abs_integral_shift_sub_le_of_lipschitz
    (hY : Measurable Y) (hg : Measurable g) (hg₀ : ∀ t, 0 ≤ g t) (hgC : ∀ t, g t ≤ C)
    {L : ℝ} (hLip : ∀ s t, |g s-g t| ≤ L*|s-t|) (a b : ℝ) :
    |(∫ ω, g (a-Y ω) ∂μ) - (∫ ω, g (b-Y ω) ∂μ)| ≤ L*|a-b| := by
  have hI (t : ℝ) : Integrable (fun ω ↦ g (t-Y ω)) μ :=
    Integrable.of_bound (hg.comp (measurable_const.sub hY)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg₀ _)]; exact hgC _)
  rw [← integral_sub (hI a) (hI b)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ω : Ω, L*|a-b| ∂μ := by
      refine integral_mono ((hI a).sub (hI b)).abs (integrable_const _) fun ω ↦ ?_
      have h := hLip (a-Y ω) (b-Y ω)
      rwa [show (a-Y ω)-(b-Y ω) = a-b by ring] at h
    _ = _ := by simp

end NHBandPoisson
