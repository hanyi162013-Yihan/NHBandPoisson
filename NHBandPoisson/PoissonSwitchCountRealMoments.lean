module

public import NHBandPoisson.PoissonSwitchMacroscopicCovariance

/-! The real-length count has mean equal to intensity times length and
a variance bound valid uniformly down to zero length. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

theorem variance_add_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X+Y;μ] ≤ 2*(Var[X;μ]+Var[Y;μ]) := by
  have hC := abs_covariance_le_scaled_variance hX hY (c:=1) zero_lt_one
  simp only [one_mul,div_one] at hC
  rw [variance_add hX hY]
  linarith [le_abs_self (cov[X,Y;μ])]

namespace PlanarPoissonSample

theorem integral_poissonLineSwitchCountReal {r : ℝ} (hr : 0 ≤ r) :
    (∫ p, poissonLineSwitchCountReal r p ∂law) = (4/Real.pi)*r := by
  let X := poissonLineSwitchCount (Ioo 0 r)
  have hX : Measurable X := measurable_poissonLineSwitchCount measurableSet_Ioo
  have hFinite : ∀ᵐ p ∂law, X p < ∞ := ae_of_all _ fun p ↦ by
    change (poissonLineSwitchObservation p).measure (Ioo 0 r) < ∞
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  change (∫ p, (X p).toReal ∂law) = _
  rw [integral_toReal hX.aemeasurable hFinite]
  change (∫⁻ p, (poissonLineSwitchObservation p).measure (Ioo 0 r) ∂law).toReal = _
  rw [← expectedPoissonLineSwitchMeasure_apply measurableSet_Ioo,expectedPoissonLineSwitchMeasure_Ioo,sub_zero,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hr)]

theorem memLp_poissonSwitchCountRealBetween {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    MemLp (poissonSwitchCountRealBetween a b) 2 law := by
  apply ((memLp_poissonLineSwitchCountReal (ha.trans hab)).sub (memLp_poissonLineSwitchCountReal ha)).ae_eq
  filter_upwards [ae_poissonLineSwitchCountReal_split ha hab] with p hp
  change poissonLineSwitchCountReal b p = poissonLineSwitchCountReal a p+poissonSwitchCountRealBetween a b p at hp
  change poissonLineSwitchCountReal b p-poissonLineSwitchCountReal a p = _
  linarith

theorem exists_variance_poissonLineSwitchCountReal_le_affine :
    ∃ C > (0:ℝ), ∀ r : ℝ, 0 ≤ r → Var[poissonLineSwitchCountReal r;law] ≤ C*(r+1) := by
  obtain ⟨D,hD,hVar⟩ := exists_poissonLineSwitchCountReal_variance_le_nat
  let K := ∫ p, (poissonUnitSwitchCount 0 p:ℝ)^2 ∂law
  have hK : 0 ≤ K := integral_nonneg (fun _ ↦ sq_nonneg _)
  refine ⟨2*(D+K+1),by linarith,?_⟩
  intro r hr
  let n := ⌊r⌋₊
  have hN : (n:ℝ) ≤ r := Nat.floor_le hr
  have hR : r ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one r).le
  let A := poissonLineSwitchCountReal (n:ℝ)
  let B := poissonSwitchCountRealBetween (n:ℝ) r
  have hA : MemLp A 2 law := memLp_poissonLineSwitchCountReal_nat n
  have hB : MemLp B 2 law := memLp_poissonSwitchCountRealBetween_of_le_unit hR
  rw [variance_congr (ae_poissonLineSwitchCountReal_split (Nat.cast_nonneg n) hN)]
  change Var[A+B;law] ≤ _
  have hA' : Var[A;law] ≤ r*D := (hVar n).trans (mul_le_mul_of_nonneg_right hN hD.le)
  have hB' : Var[B;law] ≤ K := variance_poissonSwitchCountRealBetween_le_unit_secondMoment hR
  exact (variance_add_le_two_mul_add hA hB).trans (by nlinarith [mul_nonneg hr hK])

end PlanarPoissonSample

end NHBandPoisson
