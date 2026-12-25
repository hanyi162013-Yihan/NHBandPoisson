module

public import NHBandPoisson.EigenlineBlockMassSecondOrderMarks
public import NHBandPoisson.CountDisintegrationProbabilityComparison

/-! Joint participation and entropy threshold counts follow the same
centered-energy distribution uniformly over near-origin subwindows. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem eventually_uniform_rightPointwiseEigenlineKernel_blockMassSecondOrder_cdf
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n → ∀ t : ℝ × ℝ,
      let F := cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
      |(rightPointwiseEigenlineKernel (m n + 1) (k n) z).real
        (blockMassSecondOrderLineMarks (m n + 2) (k n + 1) t) - F (min t.1 (2*t.2))| ≤ η := by
  let F (t : ℝ × ℝ) :=
    cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ) (min t.1 (2*t.2))
  let S (n : ℕ) := {p : ℂ × (ℝ × ℝ) | ‖p.1‖ ≤ r n}
  let C (n : ℕ) (p : ℂ × (ℝ × ℝ)) := |(rightPointwiseEigenlineKernel (m n + 1) (k n) p.1).real
    (blockMassSecondOrderLineMarks (m n + 2) (k n + 1) p.2) - F p.2|
  have hS (n : ℕ) : (S n).Nonempty := ⟨(0, 0, 0), by simpa only [S, mem_ofPred_eq, norm_zero] using hr n⟩
  have hC (p : ℕ → ℂ × (ℝ × ℝ)) (hp : ∀ n, p n ∈ S n) :
      Tendsto (fun n ↦ C n (p n)) atTop (𝓝 0) := by
    let z (n : ℕ) := (p n).1
    have hz (n : ℕ) : ‖z n‖ ≤ 1 := (hp n : ‖z n‖ ≤ r n).trans (hr' n)
    have hE := tendsto_length_mul_norm_sq_of_disk (fun n ↦ show ‖z n‖ ≤ r n from hp n) hRadius
    have hU := tendstoUniformly_rightEigenline_blockMassSecondOrderCDF_of_sublinearWidth
      m k z hk hK hz hWidth hScale hE
    apply tendsto_order.mpr
    refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le (abs_nonneg _), ?_⟩
    intro a ha
    filter_upwards [Metric.tendstoUniformly_iff.mp hU a ha] with n hn
    have he := rightEigenlineIncrementLaw_blockMassSecondOrder_eq (m n) (k n) (hk n)
      (z n) (hz n) (p n).2
    have h := hn (p n).2
    rw [Real.dist_eq, abs_sub_comm, he] at h
    exact h
  filter_upwards [eventually_forall_mem_of_tendsto_along_selections S hS C 0 hC (Iio η) (Iio_mem_nhds hη)]
    with n hn z hz t
  exact (hn (z,t) hz).le

theorem eventually_countingMeasure_blockMassSecondOrder_cdf
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → (∀ z ∈ U, ‖z‖ ≤ r n) → ∀ t : ℝ × ℝ,
      let F := cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
        (min t.1 (2*t.2))
      let A := blockMassSecondOrderLineMarks (m n + 2) (k n + 1) t
      let μ := rightEigenpairCountingMeasure (m n + 2) (k n + 1)
      let ν := leftEigenpairCountingMeasure (m n + 2) (k n + 1)
      |μ.real (U ×ˢ A) - F * μ.real (U ×ˢ univ)| ≤ η * μ.real (U ×ˢ univ) ∧
        |ν.real (U ×ˢ A) - F * ν.real (U ×ˢ univ)| ≤ η * ν.real (U ×ˢ univ) := by
  filter_upwards [eventually_uniform_rightPointwiseEigenlineKernel_blockMassSecondOrder_cdf
    m k hk hK hWidth hScale r hr hr' hRadius hη] with n hn U hU hSub t
  let F := cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
    (min t.1 (2*t.2))
  let A := blockMassSecondOrderLineMarks (m n + 2) (k n + 1) t
  let μ := rightEigenpairCountingMeasure (m n + 2) (k n + 1)
  let ν := leftEigenpairCountingMeasure (m n + 2) (k n + 1)
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  let : IsFiniteMeasure ν := by
    unfold ν
    rw [leftEigenpairCountingMeasure_eq_map]
    change IsFiniteMeasure (μ.map conjugateSpectralMark)
    infer_instance
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m n + 1) (k n)) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ (hk n)
  let : IsMarkovKernel (leftPointwiseEigenlineKernel (m n + 1) (k n)) :=
    isMarkovKernel_leftPointwiseEigenlineKernel _ _ (hk n)
  have hA : MeasurableSet A := measurableSet_blockMassSecondOrderLineMarks _ _ _
  have hD := (measurable_const (a := pinnedChartMassConstantWidth (m n + 1) (k n))).mul
    (measurable_pinnedProfilePartition (m n + 1) (k n))
  have hF₀ : 0 ≤ F := cdf_nonneg _ _
  have hF₁ : F ≤ 1 := cdf_le_one _ _
  exact ⟨abs_measureReal_prod_sub_mul_le_of_kernel_measureReal (g := id) measurable_id hD
      (lintegral_countingMeasure_rightPointwiseEigenlineKernel _ _ (hk n)) hU hA hF₀ hF₁ hη.le
      (fun z hz ↦ hn z (hSub z hz) t),
    abs_measureReal_prod_sub_mul_le_of_kernel_measureReal (g := Complex.conjCLE)
      Complex.conjCLE.continuous.measurable hD
      (lintegral_countingMeasure_leftPointwiseEigenlineKernel _ _ (hk n)) hU hA hF₀ hF₁ hη.le
      (fun z hz ↦ by
        rw [leftPointwiseEigenlineKernel, Kernel.comap_apply]
        exact hn _ (by simpa only [Complex.conjCLE_apply, Complex.norm_conj] using hSub z hz) t)⟩

end NHBandPoisson
