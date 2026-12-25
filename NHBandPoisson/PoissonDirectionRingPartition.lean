module

public import NHBandPoisson.PoissonDirectionRingTilt

/-! The centered score tail controls the logarithmic derivative of the
partition function, uniformly in the share and the location of the pin. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}

private theorem smallBadSet_average {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : c ≤ 1) (hf₀ : ∀ y, 0 ≤ f y) (hf₁ : ∀ y, f y ≤ 3)
    (hBad : ν.real {y | 1-c < f y} ≤ c/6 * ν.real univ) :
    ∫ y, f y ∂ν ≤ (1-c/2)*ν.real univ := by
  let A := {y | 1-c < f y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hI : Integrable f ν := by
    refine (integrable_const (3:ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    simpa only [Real.norm_of_nonneg (hf₀ y)] using hf₁ y
  have hInd : Integrable (A.indicator (fun _ ↦ (3:ℝ))) ν := (integrable_const _).indicator hA
  calc
    _ ≤ ∫ y, (1-c) + A.indicator (fun _ ↦ (3:ℝ)) y ∂ν := by
      apply integral_mono hI ((integrable_const _).add hInd)
      intro y
      change f y ≤ (1-c) + A.indicator (fun _ ↦ (3:ℝ)) y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        linarith only [hf₁ y, hc]
      · rw [indicator_of_notMem hy, add_zero]
        exact le_of_not_gt hy
    _ = (1-c)*ν.real univ + 3*ν.real A := by
      rw [integral_add (integrable_const _) hInd, integral_const, integral_indicator hA,
        setIntegral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by linarith only [hBad]

/-- Part of Step 2 of the growing-width density proof. A small exponential
score tail gives the margin needed for the Beta partition-ratio argument. -/
theorem partition_margin {δ L : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∃ c η W₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < η ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (r : Fin n), 2 ≤ n →
      ∀ q ∈ Icc 0 (1-δ), ∀ W ≥ W₀, (n:ℝ)*(2*Real.exp (-η*W)) ≤ c/6 →
      ∀ (μ : Measure (RingIncrements n)) [IsAddRightInvariant μ],
      ∀ H : (RingIncrements n) → ℝ, Measurable H →
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
      ∀ [IsFiniteMeasure (μ.withDensity (gibbsWeight (fun _ ↦ q) W H))],
        ∀ u ∈ Ioo (0:ℝ) 1,
          let base := μ.withDensity (gibbsWeight (fun _ ↦ q) W H)
          let t := tilt r q
          (1-u)*(∫ y, t y*Real.exp (u*W*t y) ∂base) ≤
            (1-c/2)*growingDensityPinPartition base W t u := by
  obtain ⟨c, ⟨hc,hc₁⟩, ε, hε, hMargin⟩ := uniform_margin hδ hδ'
  let η : ℝ := ε^2/112
  let W₀ : ℝ := 1+4*L/ε
  have hη : 0 < η := by dsimp [η]; positivity
  have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
  refine ⟨c, η, W₀, hc, hc₁, hη, hW₀, ?_⟩
  intro n r hr q hq W hW hSize μ hμ H hH hLip hBase u hu base t
  have hu' : u ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hu
  have hWp : 0 < W := hW₀.trans_le hW
  have hDrift : 2*L/W ≤ ε/2 := by
    apply (div_le_iff₀ hWp).mpr
    have hW' : 4*L/ε ≤ W := by unfold W₀ at hW; linarith
    have he := (div_le_iff₀ hε).mp hW'
    linarith
  have hRoot : Real.sqrt (28*(η*W)/W) = ε/2 := by
    have he : 28*(η*W)/W = (ε/2)^2 := by unfold η; field_simp [hWp.ne']; ring
    rw [he, Real.sqrt_sq (by positivity)]
  let Q := coeff r q u
  let A : Set (RingIncrements n) := {y | 1-c < (1-u)*t y}
  have ht : Measurable t := measurable_tilt r q
  have hA : MeasurableSet A := measurableSet_lt measurable_const (ht.const_mul (1-u))
  have hSet : A ⊆ {y | ∃ i, 2*L/W+Real.sqrt (28*(η*W)/W) < |centeredPeriodicScore Q y i|} := by
    intro y hy
    by_contra hScore
    have hGood (i : Fin n) : |centeredPeriodicScore Q y i| ≤ ε := by
      have hi : |centeredPeriodicScore Q y i| ≤ 2*L/W + Real.sqrt (28*(η*W)/W) :=
        le_of_not_gt (fun hh ↦ hScore ⟨i, hh⟩)
      exact hi.trans (by linarith [hRoot])
    have hm := hMargin Q (fun j ↦ coeff_bound r j hq hu') y hGood r
    rw [tilt_margin] at hm
    change 1-c < (1-u)*t y at hy
    linarith only [hy, hm]
  have hQ (j : Fin n) := coeff_bound r j hq hu'
  have hTail := (lintegral_mono_set (f := gibbsWeight Q W H) hSet).trans
    (gibbs_centeredScore_maxTail_le (fun j ↦ (hQ j).1) (fun j ↦ (hQ j).2.trans (by linarith))
      hWp hL hr μ hH hLip (mul_nonneg hη.le hWp.le))
  let ν := base.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (u*W*t y)))
  have hEq := tilted_measure r q u W μ hH
  have htf (y : RingIncrements n) := tilt_mem r hq.1 y
  have hBounds : ∀ᵐ y ∂base, 0 ≤ t y ∧ t y ≤ 3*q := .of_forall htf
  have hExp := integrable_growingDensityPinPartition_exp base hWp.le ht hBounds u
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hExp.hasFiniteIntegral
  have hν : ν A ≤ ENNReal.ofReal ((n:ℝ)*(2*Real.exp (-η*W))) * ν univ := by
    change (μ.withDensity _).withDensity _ A ≤ _ * (μ.withDensity _).withDensity _ univ
    rw [hEq, Measure.smul_apply, Measure.smul_apply, withDensity_apply _ hA,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [smul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    simpa only [mul_assoc, mul_left_comm, neg_mul] using
      mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (W*u*q)))) hTail
  have hBad : ν.real A ≤ c/6*ν.real univ := by
    have hReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν univ)) hν
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hReal
    exact hReal.trans (mul_le_mul_of_nonneg_right hSize (by positivity))
  have hAvg := smallBadSet_average ν (ht.const_mul (1-u)) hc₁
    (fun y ↦ mul_nonneg (sub_nonneg.mpr hu.2.le) (htf y).1)
    (fun y ↦ (mul_le_of_le_one_left (htf y).1 (by linarith [hu.1])).trans
      ((htf y).2.trans (by linarith [hq.2]))) hBad
  have hInt (f : (RingIncrements n) → ℝ) :
      (∫ y, f y ∂ν) = ∫ y, Real.exp (u*W*t y)*f y ∂base := by
    have hm : Measurable (fun y ↦ (Real.exp (u*W*t y)).toNNReal) :=
      measurable_real_toNNReal.comp
        (Real.continuous_exp.measurable.comp (ht.const_mul (u*W)))
    change (∫ y, f y ∂base.withDensity (fun y ↦ ((Real.exp (u*W*t y)).toNNReal : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hm]
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_nonneg _), smul_eq_mul]
  have hNorm : ν.real univ = growingDensityPinPartition base W t u := by
    simpa only [integral_const, smul_eq_mul, mul_one, growingDensityPinPartition] using
      (hInt (fun _ ↦ 1))
  rw [hInt, hNorm] at hAvg
  simpa only [mul_left_comm (Real.exp _), ← integral_const_mul, mul_comm (Real.exp _)] using hAvg


end NHBandPoisson.DirectionRing

