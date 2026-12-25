module

public import NHBandPoisson.ScaledSphericalShareLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-! The centered maximum of independent rate-one exponentials has
the standard Gumbel limit, with its distribution function explicit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace NHBandPoisson

def standardGumbelCDF : StieltjesFunction ℝ where
  toFun t := Real.exp (-Real.exp (-t))
  mono' := fun _ _ h ↦ Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg h)))
  right_continuous' := fun _ ↦ (((continuous_neg.rexp).neg).rexp).continuousAt.continuousWithinAt

theorem standardGumbelCDF_apply (t : ℝ) :
    standardGumbelCDF t = Real.exp (-Real.exp (-t)) := rfl

theorem tendsto_standardGumbelCDF_atBot : Tendsto standardGumbelCDF atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

theorem tendsto_standardGumbelCDF_atTop : Tendsto standardGumbelCDF atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  change Tendsto (Real.exp ∘ fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 1)
  simpa only [neg_zero, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h.neg

def standardGumbelLaw : ProbabilityMeasure ℝ :=
  ⟨standardGumbelCDF.measure, ⟨by
    rw [standardGumbelCDF.measure_univ tendsto_standardGumbelCDF_atBot tendsto_standardGumbelCDF_atTop]
    norm_num⟩⟩

theorem real_standardGumbelLaw_Iic (t : ℝ) :
    (standardGumbelLaw : Measure ℝ).real (Iic t) = Real.exp (-Real.exp (-t)) := by
  change (standardGumbelCDF.measure (Iic t)).toReal = _
  rw [standardGumbelCDF.measure_Iic tendsto_standardGumbelCDF_atBot, sub_zero, standardGumbelCDF_apply,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

def finiteRealMaximum (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin W)).Nonempty then Finset.univ.sup' h x else 0

theorem continuous_finiteRealMaximum (W : ℕ) : Continuous (finiteRealMaximum W) := by
  by_cases h : (Finset.univ : Finset (Fin W)).Nonempty
  · unfold finiteRealMaximum
    simp only [dite_eq_left h]
    exact Continuous.finset_sup'_apply (f := fun i (x : Fin W → ℝ) ↦ x i) h (fun i _ ↦ continuous_apply i)
  · unfold finiteRealMaximum
    simp only [dite_eq_right h]
    exact continuous_const

theorem finiteRealMaximum_le_iff {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) (t : ℝ) :
    finiteRealMaximum W x ≤ t ↔ ∀ i, x i ≤ t := by
  have h : (Finset.univ : Finset (Fin W)).Nonempty := ⟨⟨0, hW⟩, Finset.mem_univ _⟩
  rw [finiteRealMaximum, dite_eq_left h, Finset.sup'_le_iff]
  simp

def centeredExponentialMaximum (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  finiteRealMaximum W x - Real.log W

theorem measurable_centeredExponentialMaximum (W : ℕ) : Measurable (centeredExponentialMaximum W) :=
  ((continuous_finiteRealMaximum W).sub continuous_const).measurable

def centeredExponentialMaximumLaw (W : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (unitExpSample W) (measurable_centeredExponentialMaximum W)

theorem real_centeredExponentialMaximumLaw_Iic {W : ℕ} (hW : 0 < W) (t : ℝ)
    (hT : 0 ≤ t + Real.log W) :
    (centeredExponentialMaximumLaw W : Measure ℝ).real (Iic t) =
      (1 - Real.exp (-(t + Real.log W))) ^ W := by
  have hS : centeredExponentialMaximum W ⁻¹' Iic t =
      univ.pi (fun _ : Fin W ↦ Iic (t + Real.log W)) := by
    ext x
    change finiteRealMaximum W x - Real.log W ≤ t ↔ _
    rw [sub_le_iff_le_add, finiteRealMaximum_le_iff hW]
    simp only [mem_univ_pi, mem_Iic]
  change ((unitExpSample W).map (centeredExponentialMaximum W)).real (Iic t) = _
  rw [map_measureReal_apply (measurable_centeredExponentialMaximum W) measurableSet_Iic, hS]
  change ((Measure.pi (fun _ : Fin W ↦ expMeasure 1)) (univ.pi (fun _ ↦ Iic (t + Real.log W)))).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ((expMeasure 1).real (Iic (t + Real.log W))) ^ W = _
  rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left hT]
  simp

theorem tendsto_real_centeredExponentialMaximumLaw_Iic (t : ℝ) :
    Tendsto (fun W : ℕ ↦ (centeredExponentialMaximumLaw W : Measure ℝ).real (Iic t)) atTop
      (𝓝 ((standardGumbelLaw : Measure ℝ).real (Iic t))) := by
  rw [real_standardGumbelLaw_Iic]
  have hLog : Tendsto (fun W : ℕ ↦ Real.log (W : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (Real.tendsto_one_add_div_pow_exp (-Real.exp (-t))).congr'
  filter_upwards [hLog.eventually_ge_atTop (-t), eventually_ge_atTop 1] with W ht hW
  have hW₀ : 0 < W := hW
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW₀
  have hT : 0 ≤ t + Real.log W := by linarith
  rw [real_centeredExponentialMaximumLaw_Iic hW₀ t hT]
  have hE : Real.exp (-(t + Real.log W)) = Real.exp (-t) / W := by
    rw [neg_add_rev, Real.exp_add, Real.exp_neg (Real.log (W : ℝ)), Real.exp_log hW', div_eq_mul_inv, mul_comm]
  rw [hE, neg_div, sub_eq_add_neg]


theorem tendsto_realProbabilityMeasure_of_Iic {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (P : ι → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (h : ∀ t : ℝ, Tendsto (fun n ↦ (P n : Measure ℝ).real (Iic t)) l (𝓝 ((Q : Measure ℝ).real (Iic t)))) :
    Tendsto P l (𝓝 Q) := by
  let S : Set (Set ℝ) := {B | ∃ a b : ℝ, a < b ∧ Ioc a b = B}
  have hS : IsPiSystem S := isPiSystem_Ioc (id : ℝ → ℝ) id
  apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro B ⟨a, b, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    let a := x - ε / 2
    let b := x + ε / 2
    have ha : a < x := by dsimp [a]; linarith
    have hb : x < b := by dsimp [b]; linarith
    refine ⟨Ioc a b, ⟨a, b, ha.trans hb, rfl⟩,
      mem_of_superset (Ioo_mem_nhds ha hb) Ioo_subset_Ioc_self, ?_⟩
    intro y hy
    apply hBall
    rw [mem_ball, Real.dist_eq, abs_lt]
    change x - ε / 2 < y ∧ y ≤ x + ε / 2 at hy
    constructor <;> linarith [hy.1, hy.2]
  · rintro B ⟨a, b, hab, rfl⟩
    apply NNReal.tendsto_coe.mp
    have hEq (M : ProbabilityMeasure ℝ) :
        (M (Ioc a b) : ℝ) = (M : Measure ℝ).real (Iic b) - (M : Measure ℝ).real (Iic a) := by
      change (M : Measure ℝ).real (Ioc a b) = _
      have hSet : Iic b \ Iic a = Ioc a b := by
        ext x
        simp [and_comm, not_le]
      rw [← hSet, measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
    simp_rw [hEq]
    exact (h b).sub (h a)

theorem tendsto_centeredExponentialMaximumLaw :
    Tendsto centeredExponentialMaximumLaw atTop (𝓝 standardGumbelLaw) :=
  tendsto_realProbabilityMeasure_of_Iic _ _ tendsto_real_centeredExponentialMaximumLaw_Iic

end NHBandPoisson
