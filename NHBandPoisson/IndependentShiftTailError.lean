module

public import NHBandPoisson.IndependentSumExponentialTail
public import Mathlib.Probability.Moments.Variance

/-! An interval concentration bound controls the error from replacing
an independent shift by its mean. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {C : ℝ}

theorem abs_measureReal_Ioi_sub_Ioi_le_of_interval_concentration
    {A : Measure ℝ} [IsFiniteMeasure A] (hC : 0 ≤ C)
    (hConc : ∀ x ε : ℝ, 0 ≤ ε → A (Ioc x (x+ε)) ≤ ENNReal.ofReal (C*ε))
    (a b : ℝ) :
    |A.real (Ioi a) - A.real (Ioi b)| ≤ C * |a-b| := by
  have hOrdered (s t : ℝ) (hst : s ≤ t) :
      |A.real (Ioi s) - A.real (Ioi t)| ≤ C * (t-s) := by
    have hInt : A.real (Ioc s t) ≤ C * (t-s) := by
      have h := hConc s (t-s) (sub_nonneg.mpr hst)
      rw [add_sub_cancel] at h
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC (sub_nonneg.mpr hst)))
    have hSplit : A.real (Ioi s) = A.real (Ioc s t) + A.real (Ioi t) := by
      rw [← Ioc_union_Ioi_eq_Ioi hst, measureReal_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
    rw [hSplit, add_sub_cancel_right, abs_of_nonneg (show 0 ≤ A.real (Ioc s t) from ENNReal.toReal_nonneg)]
    exact hInt
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hOrdered a b hab
  · rw [abs_sub_comm (A.real (Ioi a)) (A.real (Ioi b)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hOrdered b a hba

theorem abs_measureReal_exceedance_sub_shift_le_of_indepFun
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hC : 0 ≤ C) (hI : Integrable Y μ)
    (hConc : ∀ x ε : ℝ, 0 ≤ ε → μ.map X (Ioc x (x+ε)) ≤ ENNReal.ofReal (C*ε))
    (t m : ℝ) :
    |(μ.map (fun ω ↦ X ω+Y ω)).real (Ioi t) - (μ.map X).real (Ioi (t-m))| ≤
      C * (∫ ω, |Y ω-m| ∂μ) := by
  let A := μ.map X
  let F (ω : Ω) : ℝ := A.real (Ioi (t-Y ω))
  let a := A.real (Ioi (t-m))
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hM : Measurable (fun y : ℝ ↦ A.real (Ioi (t-y))) :=
    (show Monotone (fun y : ℝ ↦ A.real (Ioi (t-y))) from fun y z hyz ↦
      measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left hyz t))).measurable
  have hF : Integrable F μ := by
    refine Integrable.of_bound (hM.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hConst : Integrable (fun _ : Ω ↦ a) μ := integrable_const a
  have hYI : Integrable (fun ω ↦ C * |Y ω - m|) μ :=
    (hI.sub (integrable_const m)).abs.const_mul C
  rw [measureReal_map_add_Ioi_of_indepFun hX hY hInd]
  change |(∫ ω, F ω ∂μ)-a| ≤ _
  have he : (∫ _ : Ω, a ∂μ) = a := by simp
  rw [← he, ← integral_sub hF hConst, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (hF.sub hConst).abs hYI ?_)
  apply ae_of_all
  intro ω
  have hb := abs_measureReal_Ioi_sub_Ioi_le_of_interval_concentration hC hConc
    (t-Y ω) (t-m)
  have he' : (t-Y ω)-(t-m) = -(Y ω-m) := by ring
  rw [he', abs_neg] at hb
  exact hb

theorem integral_abs_sub_mean_le_sqrt_variance (hY : MemLp Y 2 μ) :
    (∫ ω, |Y ω - (∫ u, Y u ∂μ)| ∂μ) ≤ Real.sqrt (variance Y μ) := by
  let m := ∫ u, Y u ∂μ
  let D (ω : Ω) : ℝ := |Y ω-m|
  have hD : MemLp D 2 μ := by
    simpa only [D, Real.norm_eq_abs, Pi.sub_apply] using (hY.sub (memLp_const m)).norm
  have h := variance_nonneg D μ
  rw [variance_eq_sub hD] at h
  have hSq : (∫ ω, D ω ∂μ)^2 ≤ ∫ ω, (Y ω-m)^2 ∂μ := by
    apply sub_nonneg.mp
    simpa only [Pi.pow_apply, D, sq_abs] using h
  rw [variance_eq_integral hY.aemeasurable]
  exact Real.le_sqrt_of_sq_le hSq

end NHBandPoisson
