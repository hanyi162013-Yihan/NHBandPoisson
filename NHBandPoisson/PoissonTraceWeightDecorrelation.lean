module

public import NHBandPoisson.PoissonTraceMixtureLimit

/-! The spectral tests decorrelate from arbitrary bounded measurable
trace weights under all admissible trace mixtures simultaneously. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

def traceSpectralTestProductError {W L : ℕ}
    (M : Measure (BandMatrix W L)) (ρ : Measure ℂ) (z : ℂ)
    (g : ℂ → ℝ) (f : BoundedContinuousFunction PlanarVagueMeasure ℝ) : ℝ :=
  (∫ p, g p.1*f (scaledSpectralConfiguration
    (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z p.2) ∂ρ ⊗ₘ traceConditionedMatrixKernel M) -
    (∫ t, g t ∂ρ)*(∫ x, f x ∂unitPlanarPoissonLaw)

set_option maxHeartbeats 4000000 in
theorem norm_traceSpectralTestProductError_le {W L : ℕ}
    (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (ρ : Measure ℂ) [IsProbabilityMeasure ρ] (z : ℂ)
    (f : BoundedContinuousFunction PlanarVagueMeasure ℝ) {C : ℝ}
    (h : ∀ᵐ t ∂ρ, ‖(∫ x, f x ∂traceConditionedSpectralPointProcessLaw M z t) -
      (∫ x, f x ∂unitPlanarPoissonLaw)‖ ≤ C)
    (g : ℂ → ℝ) (hg : Measurable g) (hg₀ : ∀ᵐ t ∂ρ, ‖g t‖ ≤ 1) :
    ‖traceSpectralTestProductError M ρ z g f‖ ≤ C := by
  let K := traceConditionedMatrixKernel M
  let S := scaledSpectralConfiguration (W := W) (L := L)
    (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z
  have hS : Measurable S := measurable_scaledSpectralConfiguration _ _
  let c := ∫ x, f x ∂unitPlanarPoissonLaw
  let H (t : ℂ) := ∫ A, f (S A) ∂K t
  let J (p : ℂ × BandMatrix W L) := g p.1*f (S p.2)
  have hJ : Measurable J := (hg.comp measurable_fst).mul (f.continuous.measurable.comp (hS.comp measurable_snd))
  have hI : Integrable J (ρ ⊗ₘ K) := by
    apply Integrable.of_bound hJ.aestronglyMeasurable ‖f‖
    have hLift := Measure.ae_compProd_of_ae_fst K
      (measurableSet_le hg.norm measurable_const) hg₀
    filter_upwards [hLift] with p hp
    change ‖g p.1*f (S p.2)‖ ≤ ‖f‖
    rw [norm_mul]
    exact (mul_le_mul hp (f.norm_coe_le_norm (S p.2)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hG : Integrable g ρ := Integrable.of_bound hg.aestronglyMeasurable 1 hg₀
  have hInner (t : ℂ) : (∫ A, J (t,A) ∂K t) = g t*H t :=
    integral_const_mul (L := ℝ) (μ := K t) (g t) (fun A ↦ f (S A))
  have hGH' : Integrable (fun t ↦ ∫ A, J (t,A) ∂K t) ρ := hI.integral_compProd
  have hGH : Integrable (fun t ↦ g t*H t) ρ := by simpa only [hInner] using hGH'
  have hH (t : ℂ) : H t = ∫ x, f x ∂traceConditionedSpectralPointProcessLaw M z t := by
    change _ = ∫ x, f x ∂(K t).map S
    rw [integral_map hS.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  change ‖(∫ p, J p ∂ρ ⊗ₘ K) - (∫ t,g t ∂ρ)*c‖ ≤ C
  rw [Measure.integral_compProd hI,← integral_mul_const]
  simp only [hInner]
  rw [← integral_sub hGH (hG.mul_const c)]
  have hBound : ∀ᵐ t ∂ρ, ‖g t*H t-g t*c‖ ≤ C := by
    filter_upwards [h,hg₀] with t ht ht'
    rw [← mul_sub,norm_mul]
    have hNorm : ‖H t-c‖ ≤ C := by rw [hH]; exact ht
    exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans ((one_mul _).trans_le hNorm)
  simpa using norm_integral_le_of_norm_le_const hBound

def BulkPoissonTraceWeightDecorrelation : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ R : ℕ → ℝ, (∀ n, 1 ≤ R n) →
    Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0) →
    ∀ (f : BoundedContinuousFunction PlanarVagueMeasure ℝ) {ε : ℝ}, 0 < ε →
      ∀ᶠ n in atTop, ∀ (z : ℂ) (ρ : ProbabilityMeasure ℂ),
        (∀ᵐ t ∂(ρ : Measure ℂ), (z,t) ∈ PrescribedTraceDomain (W n) (L n) δ (R n)) →
        ∀ (g : ℂ → ℝ), Measurable g → (∀ᵐ t ∂(ρ : Measure ℂ), ‖g t‖ ≤ 1) →
        ‖traceSpectralTestProductError (centeredRingLaw (W n) (L n)) (ρ : Measure ℂ) z g f‖ < ε ∧
        ‖traceSpectralTestProductError (centeredOpenLaw (W n) (L n)) (ρ : Measure ℂ) z g f‖ < ε

theorem bulkPoissonTraceWeightDecorrelation_of_prescribedTrace
    (h : BulkPrescribedTracePoissonLimit) : BulkPoissonTraceWeightDecorrelation := by
  intro δ hδ hδ' W L hW hL hN hScale R hR hGrowth f ε hε
  filter_upwards [eventually_uniform_prescribedTracePoissonTests h hδ hδ' W L hW hL hN hScale
    R hR hGrowth f (half_pos hε)] with n hn z ρ hρ g hg hg₀
  exact ⟨(norm_traceSpectralTestProductError_le _ _ z f
      (hρ.mono fun t ht ↦ (by simpa only [Real.dist_eq,Real.norm_eq_abs] using (hn (z,t) ht).1.le))
        g hg hg₀).trans_lt (half_lt_self hε),
    (norm_traceSpectralTestProductError_le _ _ z f
      (hρ.mono fun t ht ↦ (by simpa only [Real.dist_eq,Real.norm_eq_abs] using (hn (z,t) ht).2.le))
        g hg hg₀).trans_lt (half_lt_self hε)⟩

end NHBandPoisson
