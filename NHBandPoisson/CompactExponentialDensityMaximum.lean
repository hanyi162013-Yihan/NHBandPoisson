module

public import NHBandPoisson.PositiveDensityMoments
public import NHBandPoisson.SphericalMaximumGumbel

/-! On a compact space, normalized exponential weights concentrate
at the unique maximizer of a continuous score. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem integrable_exp_continuousMap (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) (a : ℝ) :
    Integrable (fun x ↦ Real.exp (a*f x)) μ :=
  (Real.continuous_exp.comp (f.continuous.const_mul a)).integrable_of_hasCompactSupport (.of_compactSpace _)

def compactExponentialDensityLaw (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℝ)) (a : ℝ) :
    ProbabilityMeasure X :=
  normalizedPositiveDensityLaw μ (fun x ↦ Real.exp (a*f x))
    (Real.continuous_exp.comp (f.continuous.const_mul a)).measurable
    (integrable_exp_continuousMap μ f a) (fun _ ↦ Real.exp_pos _)

theorem real_compactExponentialDensityLaw_apply
    (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℝ)) (a : ℝ) {U : Set X} (hU : MeasurableSet U) :
    (compactExponentialDensityLaw μ f a : Measure X).real U =
      (∫ x in U, Real.exp (a*f x) ∂μ)/(∫ x, Real.exp (a*f x) ∂μ) := by
  let w (x : X) := Real.exp (a*f x)
  let Z := ∫ x, w x ∂μ
  let D (x : X) := ENNReal.ofReal (w x/Z)
  have hw : Measurable w := (Real.continuous_exp.comp (f.continuous.const_mul a)).measurable
  have hZ : 0 < Z := integral_pos_of_measurable_pos μ hw (integrable_exp_continuousMap μ f a)
    (fun _ ↦ Real.exp_pos _)
  change (μ.withDensity D).real U = _
  rw [withDensity_real_apply_eq_integral (hw.div_const _).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hU.nullMeasurableSet,← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) hZ.le)

theorem exists_real_compactExponentialDensityLaw_closed_le_exp
    [T2Space X] (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (f : C(X, ℝ)) (x₀ : X) (hMax : ∀ x ≠ x₀, f x < f x₀)
    {U : Set X} (hU : IsClosed U) (hx : x₀ ∉ U) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ a ≥ (0:ℝ),
      (compactExponentialDensityLaw μ f a : Measure X).real U ≤ C*Real.exp (-(δ*a)) := by
  have hD : ∃ d : ℝ, d < f x₀ ∧ ∀ x ∈ U, f x ≤ d := by
    by_cases hEmpty : U.Nonempty
    · obtain ⟨x,hxU,hxMax⟩ := hU.isCompact.exists_isMaxOn hEmpty f.continuous.continuousOn
      exact ⟨f x,hMax x (fun hn ↦ hx (hn ▸ hxU)),fun _ hy ↦ hxMax hy⟩
    · exact ⟨f x₀-1,by linarith,fun x hx' ↦ (hEmpty ⟨x,hx'⟩).elim⟩
  obtain ⟨d,hd,hD⟩ := hD
  let r := (d+f x₀)/2
  let V := {x : X | r < f x}
  have hV : IsOpen V := isOpen_lt continuous_const f.continuous
  have hxV : x₀ ∈ V := by change r < f x₀; dsimp [r]; linarith
  have hMass : 0 < μ.real V :=
    ENNReal.toReal_pos (ne_of_gt (hV.measure_pos μ ⟨x₀,hxV⟩)) (measure_ne_top _ _)
  refine ⟨(μ.real V)⁻¹,r-d,by dsimp [r]; linarith,?_⟩
  intro a ha
  let w (x : X) := Real.exp (a*f x)
  let Z := ∫ x, w x ∂μ
  have hwI := integrable_exp_continuousMap μ f a
  have hUHi : (∫ x in U, w x ∂μ) ≤ Real.exp (a*d) := by
    have h := integral_mono_ae (hwI.mono_measure Measure.restrict_le_self) (integrable_const (Real.exp (a*d)))
      (show ∀ᵐ x ∂μ.restrict U, w x ≤ Real.exp (a*d) from by
        filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD x hx) ha))
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] at h
    exact h.trans (mul_le_of_le_one_left (Real.exp_nonneg _) measureReal_le_one)
  have hZLo : Real.exp (a*r)*μ.real V ≤ Z := by
    have h := integral_mono_ae (integrable_const (Real.exp (a*r))) (hwI.mono_measure Measure.restrict_le_self)
      (show ∀ᵐ x ∂μ.restrict V, Real.exp (a*r) ≤ w x from by
        filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show r < f x from hx).le ha))
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm] at h
    exact h.trans (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun x ↦ Real.exp_nonneg _) hwI)
  have hZ₀ : 0 < Z := (mul_pos (Real.exp_pos _) hMass).trans_le hZLo
  rw [real_compactExponentialDensityLaw_apply μ f a hU.measurableSet]
  change (∫ x in U, w x ∂μ)/Z ≤ _
  calc
    _ ≤ Real.exp (a*d)/Z := div_le_div_of_nonneg_right hUHi hZ₀.le
    _ ≤ Real.exp (a*d)/(Real.exp (a*r)*μ.real V) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos (Real.exp_pos _) hMass) hZLo
    _ = _ := by rw [show -((r-d)*a) = a*d-a*r by ring,Real.exp_sub]; ring

theorem tendsto_compactExponentialDensityLaw_dirac_of_unique_max
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (f : C(Y, ℝ)) (y₀ : Y) (hMax : ∀ y ≠ y₀, f y < f y₀) :
    Tendsto (fun n : ℕ ↦ compactExponentialDensityLaw μ f (n:ℝ)) atTop (𝓝 (diracProba y₀)) := by
  let P (n : ℕ) := compactExponentialDensityLaw μ f (n:ℝ)
  let R (n : ℕ) := (P n : Measure Y)
  let _ (n : ℕ) : IsProbabilityMeasure (R n) := inferInstanceAs (IsProbabilityMeasure (P n : Measure Y))
  have h := tendsto_observationLaw_of_dist_tendsto_zero R
    (F := fun _ _ ↦ y₀) (G := fun _ ↦ id) (fun _ ↦ measurable_const) (fun _ ↦ measurable_id)
    (Q := diracProba y₀) ?_ ?_
  · apply h.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change (R n).map id = R n
    exact Measure.map_id
  · apply tendsto_const_nhds.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.dirac y₀ = (R n).map (fun _ ↦ y₀)
    rw [Measure.map_const,measure_univ,one_smul]
  · intro ε hε
    let U : Set Y := {y | ε ≤ dist y₀ y}
    have hU : IsClosed U := isClosed_le continuous_const (continuous_const.dist continuous_id)
    have hNot : y₀ ∉ U := by simpa [U] using hε.not_ge
    obtain ⟨C,δ,hδ,hC⟩ := exists_real_compactExponentialDensityLaw_closed_le_exp μ f y₀ hMax hU hNot
    have hA : Tendsto (fun n : ℕ ↦ δ*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    have hE := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hA)).const_mul C
    rw [mul_zero] at hE
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hE
    have hSub : {y : Y | ε < dist y₀ y} ⊆ U := by
      intro y hy
      change ε ≤ dist y₀ y
      exact (show ε < dist y₀ y from hy).le
    exact (measureReal_mono hSub (measure_ne_top (R n) U)).trans (hC _ (Nat.cast_nonneg n))

end NHBandPoisson
