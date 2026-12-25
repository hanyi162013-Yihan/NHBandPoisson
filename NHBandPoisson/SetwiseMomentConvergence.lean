module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Setwise convergence transfers expectations with uniformly bounded second moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

private theorem integrable_and_tendsto_integral_of_setwise_of_sq_nonneg
    (μ : ℕ → Measure X) (ν : Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν]
    (hμ : ∀ E, MeasurableSet E → Tendsto (fun n ↦ μ n E) atTop (𝓝 (ν E)))
    {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ} (_hM₀ : 0 ≤ M) (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ n) ≤ ENNReal.ofReal M) :
    Integrable f ν ∧ Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let b (t : ℝ) := (Ioc 0 1).indicator (1 : ℝ → ℝ) t +
    (Ioi 1).indicator (fun t : ℝ ↦ M * t ^ (-2 : ℝ)) t
  have hb : Integrable b volume := by
    apply Integrable.add
    · exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)
    · exact (integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
          (by norm_num : (0 : ℝ) < 1)).const_mul M)
  let E (t : ℝ) := {x | t < f x}
  let ρ := (volume : Measure ℝ).restrict (Ioi 0)
  have hMeas (n : ℕ) : Measurable (fun t ↦ μ n (E t)) :=
    (show Antitone (fun t ↦ μ n (E t)) from
      fun _ _ h ↦ measure_mono (fun _ hx ↦ h.trans_lt hx)).measurable
  have hBd (n : ℕ) : ∀ᵐ t ∂ρ, μ n (E t) ≤ ENNReal.ofReal (b t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    by_cases ht' : t ≤ 1
    · have hIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨ht,ht'⟩
      have hIoi : t ∉ Ioi (1 : ℝ) := not_lt.mpr ht'
      have he : b t = 1 := by simp [b,indicator_of_mem hIoc,indicator_of_notMem hIoi]
      rw [he,ENNReal.ofReal_one]
      exact prob_le_one
    · have hIoc : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ ht' h.2
      have hIoi : t ∈ Ioi (1 : ℝ) := lt_of_not_ge ht'
      have ht₀ : 0 < t := ht
      have ht₂ : 0 < t^2 := pow_pos ht₀ 2
      have he : b t = M / t^2 := by
        simp only [b,indicator_of_notMem hIoc,indicator_of_mem hIoi,zero_add]
        rw [Real.rpow_neg ht₀.le,Real.rpow_two,div_eq_mul_inv]
      let g (x : X) := ENNReal.ofReal (f x ^ 2)
      have hg : Measurable g := (hf.pow_const 2).ennreal_ofReal
      have hSub : E t ⊆ {x | ENNReal.ofReal (t^2) ≤ g x} := by
        intro x hx
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht₀.le hx.le _)
      rw [he,ENNReal.ofReal_div_of_pos ht₂]
      exact (measure_mono hSub).trans
        ((meas_ge_le_lintegral_div hg.aemeasurable (ENNReal.ofReal_pos.mpr ht₂).ne'
          ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right (hM n) _))
  have hBfin : (∫⁻ t, ENNReal.ofReal (b t) ∂ρ) ≠ ⊤ :=
    hb.restrict.lintegral_lt_top.ne
  have hL (t : ℝ) : Tendsto (fun n ↦ μ n (E t)) atTop (𝓝 (ν (E t))) :=
    hμ (E t) (measurableSet_lt measurable_const hf)
  have hInt : Tendsto (fun n ↦ ∫⁻ t, μ n (E t) ∂ρ) atTop (𝓝 (∫⁻ t, ν (E t) ∂ρ)) :=
    tendsto_lintegral_of_dominated_convergence' (fun t ↦ ENNReal.ofReal (b t))
      (fun n ↦ (hMeas n).aemeasurable) hBd hBfin (Eventually.of_forall hL)
  have hBound (n : ℕ) : (∫⁻ t, μ n (E t) ∂ρ) ≤ ∫⁻ t, ENNReal.ofReal (b t) ∂ρ :=
    lintegral_mono_ae (hBd n)
  have hνfin : (∫⁻ t, ν (E t) ∂ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin (le_of_tendsto hInt (Eventually.of_forall hBound))
  have hEq (P : Measure X) : (∫⁻ x, ENNReal.ofReal (f x) ∂P) =
      ∫⁻ t, P (E t) ∂ρ :=
    lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hf₀) hf.aemeasurable
  have hI (P : Measure X) (hP : (∫⁻ t, P (E t) ∂ρ) ≠ ⊤) : Integrable f P := by
    apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Eventually.of_forall hf₀)).mp
    rwa [hEq]
  refine ⟨hI ν hνfin,?_⟩
  have hT := (ENNReal.continuousAt_toReal hνfin).tendsto.comp hInt
  have hReal (P : Measure X) (hP : (∫⁻ t, P (E t) ∂ρ) ≠ ⊤) :
      (∫⁻ t, P (E t) ∂ρ).toReal = ∫ x, f x ∂P := by
    rw [← hEq,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hf₀) (hI P hP).aestronglyMeasurable]
  rw [hReal ν hνfin] at hT
  exact hT.congr (fun n ↦ hReal (μ n) (ne_top_of_le_ne_top hBfin (hBound n)))

theorem integrable_and_tendsto_integral_of_setwise_of_sq
    (μ : ℕ → Measure X) (ν : Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν]
    (hμ : ∀ E, MeasurableSet E → Tendsto (fun n ↦ μ n E) atTop (𝓝 (ν E)))
    {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ n) ≤ ENNReal.ofReal M) :
    Integrable f ν ∧ Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let p (x : X) := max (f x) 0
  let q (x : X) := max (-f x) 0
  have hp : Measurable p := hf.max measurable_const
  have hq : Measurable q := hf.neg.max measurable_const
  have hp₀ (x : X) : 0 ≤ p x := le_max_right _ _
  have hq₀ (x : X) : 0 ≤ q x := le_max_right _ _
  have hp₂ (x : X) : p x ^ 2 ≤ f x ^ 2 := by
    dsimp [p]
    by_cases h : 0 ≤ f x
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h)]
      simpa using sq_nonneg (f x)
  have hq₂ (x : X) : q x ^ 2 ≤ f x ^ 2 := by
    dsimp [q]
    by_cases h : 0 ≤ -f x
    · rw [max_eq_left h,neg_sq]
    · rw [max_eq_right (le_of_not_ge h)]
      simpa using sq_nonneg (f x)
  obtain ⟨hpi,hPL⟩ := integrable_and_tendsto_integral_of_setwise_of_sq_nonneg μ ν hμ hp hp₀ hM₀
    (fun n ↦ (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hp₂ x)).trans (hM n))
  obtain ⟨hqi,hQL⟩ := integrable_and_tendsto_integral_of_setwise_of_sq_nonneg μ ν hμ hq hq₀ hM₀
    (fun n ↦ (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hq₂ x)).trans (hM n))
  have hEq : p - q = f := by
    funext x
    change max (f x) 0 - max (-f x) 0 = f x
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have hInt (n : ℕ) : Integrable f (μ n) := by
    have hSq : Integrable (fun x ↦ f x ^ 2) (μ n) :=
      (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ sq_nonneg (f x))).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM n))
    apply ((integrable_const (1 : ℝ)).add hSq).mono hf.aestronglyMeasurable
    refine Eventually.of_forall fun x ↦ ?_
    change ‖f x‖ ≤ ‖1 + f x ^ 2‖
    rw [Real.norm_of_nonneg (show 0 ≤ 1 + f x ^ 2 by positivity),Real.norm_eq_abs]
    have h := sq_nonneg (|f x| - (1/2 : ℝ))
    rw [sub_sq,sq_abs] at h
    linarith only [h]
  refine ⟨hEq ▸ hpi.sub hqi,?_⟩
  have hCut (P : Measure X) [IsFiniteMeasure P] (hfP : Integrable f P) :
      (∫ x, p x ∂P) - (∫ x, q x ∂P) = ∫ x, f x ∂P := by
    have hpP : Integrable p P := hfP.sup (integrable_const 0)
    have hqP : Integrable q P := hfP.neg.sup (integrable_const 0)
    rw [← integral_sub hpP hqP]
    exact congrArg (fun g : X → ℝ ↦ ∫ x, g x ∂P) hEq
  have h := hPL.sub hQL
  rw [hCut ν (hEq ▸ hpi.sub hqi)] at h
  exact h.congr (fun n ↦ hCut (μ n) (hInt n))

end NHBandPoisson
