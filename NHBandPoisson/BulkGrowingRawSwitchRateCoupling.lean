module

public import NHBandPoisson.BulkGrowingRawSwitchProfile
public import NHBandPoisson.PoissonCountNormalizedSwitchBridge

/-! The raw path coupling also gives convergence of each matrix view’s
observed switch rate to the Poisson intensity. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandSwitchCountRealRate {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool) : ℝ :=
  bandSegmentSwitchCountAtNat s z r A v/(r:ℝ)

theorem measurable_bandSwitchCountRealRate {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandSwitchCountRealRate (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ (measurable_bandSegmentSwitchCountAtNat s z r v).div_const _

set_option maxHeartbeats 7000000 in
theorem ae_tendsto_bandSwitchCountRealRate_of_rawCoupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {τ : Ω → State} (hτ : MeasurePreserving τ P law)
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (A : ∀ n, Ω → BandMatrix (W n) (L n)) (hR : Tendsto r atTop atTop)
    (hApprox : ∀ᵐ p ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v : Bool) (t : unitInterval),
      |bandJointRawCenteredSwitchProfile (s n) (z n) (r n) (A n p) v t-
        poissonInterpolatedCenteredSwitchPath (r n) (τ p) t| < ε) :
    ∀ᵐ p ∂P, Tendsto (fun n ↦ bandSwitchCountRealRate (s n) (z n) (r n) (A n p))
      atTop (𝓝 (fun _ ↦ 4/Real.pi)) := by
  have hRSqrt : Tendsto (fun n ↦ Real.sqrt (r n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hR)
  filter_upwards [hApprox,hτ.quasiMeasurePreserving.ae ae_poissonInterpolatedCenteredSwitchPath_one_eq,
    hτ.quasiMeasurePreserving.ae ae_tendsto_poissonLineSwitchRate_nat] with p hA hEnd hPoisson
  apply tendsto_pi_nhds.mpr
  intro v
  let E (n : ℕ) := bandJointRawCenteredSwitchProfile (s n) (z n) (r n) (A n p) v 1-
    poissonInterpolatedCenteredSwitchPath (r n) (τ p) 1
  have hE : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hA ε hε] with n hn
    rw [Real.dist_eq,sub_zero]
    exact hn v 1
  have he (n : ℕ) : E n/Real.sqrt (r n:ℝ) =
      bandSwitchCountRealRate (s n) (z n) (r n) (A n p) v-poissonSwitchCountRealRate (r n) (τ p) := by
    unfold E
    rw [hEnd (r n)]
    simp only [bandJointRawCenteredSwitchProfile,show ((1:unitInterval):ℝ) = 1 from rfl,one_mul]
    change (((bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) v)-(4/Real.pi)*(r n:ℝ))/Real.sqrt (r n:ℝ)-
      (poissonLineSwitchCountReal (r n:ℝ) (τ p)-(4/Real.pi)*(r n:ℝ))/Real.sqrt (r n:ℝ))/Real.sqrt (r n:ℝ) =
        bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) v/(r n:ℝ)-
          poissonLineSwitchCountReal (r n:ℝ) (τ p)/(r n:ℝ)
    rw [← sub_div,div_div,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),← sub_div]
    congr 1
    ring
  have hp : Tendsto (fun n ↦ poissonSwitchCountRealRate (r n) (τ p)) atTop (𝓝 (4/Real.pi)) :=
    hPoisson.comp hR
  have h := (hE.div_atTop hRSqrt).add hp
  rw [zero_add] at h
  exact h.congr (fun n ↦ by rw [he,sub_add_cancel])

end NHBandPoisson
