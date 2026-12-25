module

public import NHBandPoisson.SubcriticalRingProjectorMoments
public import NHBandPoisson.CountDisintegrationObservableComparison

/-! Mixed-power sums over actual eigenpair marks factor into the
expected spectral count and the limiting centered-energy moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem eventually_countingMeasure_blockMassSecondOrder_mixedPower
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (a b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → (∀ z ∈ U, ‖z‖ ≤ r n) →
      let A := U ×ˢ (univ : Set (BandMatrix (m n+2) (k n+1)))
      let G := markedBlockMassSecondOrderMixedPower a b
      let c := centeredBridgeEnergyMixedMomentAtOrigin a b
      let μ := rightEigenpairCountingMeasure (m n+2) (k n+1)
      let ν := leftEigenpairCountingMeasure (m n+2) (k n+1)
      (IntegrableOn (G ∘ Prod.snd) A μ ∧
        |(∫ p in A, G p.2 ∂μ)-c*μ.real A| ≤ ε*μ.real A) ∧
      (IntegrableOn (G ∘ Prod.snd) A ν ∧
        |(∫ p in A, G p.2 ∂ν)-c*ν.real A| ≤ ε*ν.real A) := by
  filter_upwards [eventually_uniform_rightPointwiseEigenlineKernel_blockMassSecondOrder_mixedPower
    m k hk hK hWidth hScale r hr hr' hRadius a b hε] with n hn U hU hSub
  let μ := rightEigenpairCountingMeasure (m n+2) (k n+1)
  let ν := leftEigenpairCountingMeasure (m n+2) (k n+1)
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  let : IsFiniteMeasure ν := by
    unfold ν
    rw [leftEigenpairCountingMeasure_eq_map]
    change IsFiniteMeasure (μ.map conjugateSpectralMark)
    infer_instance
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m n+1) (k n)) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ (hk n)
  let : IsMarkovKernel (leftPointwiseEigenlineKernel (m n+1) (k n)) :=
    isMarkovKernel_leftPointwiseEigenlineKernel _ _ (hk n)
  have hG := measurable_markedBlockMassSecondOrderMixedPower (m n+2) (k n+1) a b
  have hc := centeredBridgeEnergyMixedMomentAtOrigin_nonneg a b
  have hD := (measurable_const (a := pinnedChartMassConstantWidth (m n+1) (k n))).mul
    (measurable_pinnedProfilePartition (m n+1) (k n))
  exact ⟨integral_and_abs_sub_mass_mul_le_of_kernel_integral (g := id) measurable_id hD
      (lintegral_countingMeasure_rightPointwiseEigenlineKernel _ _ (hk n)) hU hG hc hε.le
      (fun z hz ↦ hn z (hSub z hz)),
    integral_and_abs_sub_mass_mul_le_of_kernel_integral (g := Complex.conjCLE)
      Complex.conjCLE.continuous.measurable hD
      (lintegral_countingMeasure_leftPointwiseEigenlineKernel _ _ (hk n)) hU hG hc hε.le
      (fun z hz ↦ by
        rw [leftPointwiseEigenlineKernel,Kernel.comap_apply]
        exact hn _ (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hSub z hz))⟩

end NHBandPoisson
