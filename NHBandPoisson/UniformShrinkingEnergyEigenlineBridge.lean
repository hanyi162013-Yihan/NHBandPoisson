module

public import NHBandPoisson.LengthEnergyEigenlineBridge

/-! The exact eigenline convergence is uniform over shrinking spectral disks. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_forall_mem_of_tendsto_along_selections
    {Z X : Type*} [TopologicalSpace X] (S : ℕ → Set Z) (hS : ∀ n, (S n).Nonempty)
    (P : ℕ → Z → X) (p : X)
    (h : ∀ z : ℕ → Z, (∀ n, z n ∈ S n) → Tendsto (fun n ↦ P n (z n)) atTop (𝓝 p))
    (U : Set X) (hU : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop, ∀ z ∈ S n, P n z ∈ U := by
  classical
  let z (n : ℕ) := if hb : ∃ z ∈ S n, P n z ∉ U then Classical.choose hb else Classical.choose (hS n)
  have hz (n : ℕ) : z n ∈ S n := by
    unfold z
    split_ifs with hb
    · exact (Classical.choose_spec hb).1
    · exact Classical.choose_spec (hS n)
  filter_upwards [(h z hz).eventually hU] with n hn u hu
  by_contra hb
  have hx : ∃ z ∈ S n, P n z ∉ U := ⟨u, hu, hb⟩
  have he : z n = Classical.choose hx := dite_eq_left hx
  rw [he] at hn
  exact (Classical.choose_spec hx).2 hn

theorem tendsto_length_mul_norm_sq_of_disk {k : ℕ → ℕ} {r : ℕ → ℝ} {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ r n)
    (hR : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hz n) 2) (Nat.cast_nonneg _)) hR

theorem eventually_uniform_pointwisePinnedIncrement_tvDist_of_length_mul_radius
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hLog : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      tvDist (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n + 1)))
        (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1))) < ε := by
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  have hS (n : ℕ) : (S n).Nonempty := ⟨0, by simpa only [S, mem_ofPred_eq, norm_zero] using hr n⟩
  exact eventually_forall_mem_of_tendsto_along_selections S hS
    (fun n z ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1))))
    0 (fun z hz ↦ tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_length_mul_energy m k z hk
      (fun n ↦ (show ‖z n‖ ≤ r n from hz n).trans (hr' n)) hWidth hLog
      (tendsto_length_mul_norm_sq_of_disk hz hR)) (Iio ε) (Iio_mem_nhds hε)

theorem eventually_uniform_eigenline_pathLaws_of_length_mul_radius
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hLog : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2) atTop (𝓝 0))
    {U V : Set (ProbabilityMeasure C(unitInterval, ℝ))}
    (hU : U ∈ 𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one))
    (hV : V ∈ 𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      let T := ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))
      (rightEigenlineIncrementLaw (m n) (k n) (hk n) z).map T ∈ U ∧
      (leftEigenlineIncrementLaw (m n) (k n) (hk n) z).map T ∈ V := by
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  have hS (n : ℕ) : (S n).Nonempty := ⟨0, by simpa only [S, mem_ofPred_eq, norm_zero] using hr n⟩
  let T (n : ℕ) := ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))
  let P (n : ℕ) (z : ℂ) :=
    ((rightEigenlineIncrementLaw (m n) (k n) (hk n) z).map (T n),
      (leftEigenlineIncrementLaw (m n) (k n) (hk n) z).map (T n))
  let p := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  have h (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) :
      Tendsto (fun n ↦ P n (z n)) atTop (𝓝 (p, p)) := by
    have hZ (n : ℕ) : ‖z n‖ ≤ 1 := (show ‖z n‖ ≤ r n from hz n).trans (hr' n)
    have hE := tendsto_length_mul_norm_sq_of_disk hz hR
    exact (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy m k z hk hK hZ hWidth hLog hE).prodMk_nhds
      (tendsto_leftEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy m k z hk hK hZ hWidth hLog hE)
  exact eventually_forall_mem_of_tendsto_along_selections S hS P (p, p) h (U ×ˢ V) (prod_mem_nhds hU hV)

end NHBandPoisson
