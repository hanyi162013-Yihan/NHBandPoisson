module

public import NHBandPoisson.SubcriticalRingMassSecondOrderFiniteMoments

/-! The limiting mixed moments transfer to the physical pointwise
eigenline projector kernels uniformly in a shrinking origin disk. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def markedBlockMassSecondOrderMixedPower {W ℓ : ℕ} (a b : ℕ) (P : BandMatrix W ℓ) : ℝ :=
  let x := markedBlockMassSecondOrderObservation P
  x.1^a*x.2^b

theorem measurable_markedBlockMassSecondOrderMixedPower (W ℓ a b : ℕ) :
    Measurable (markedBlockMassSecondOrderMixedPower (W := W) (ℓ := ℓ) a b) := by
  have h := measurable_markedBlockMassSecondOrderObservation W ℓ
  exact (h.fst.pow_const a).mul (h.snd.pow_const b)

def centeredBridgeEnergyMixedMomentAtOrigin (a b : ℕ) : ℝ :=
  (∫ x, x^(a+b) ∂(quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ))/(2:ℝ)^b

theorem centeredBridgeEnergyMixedMomentAtOrigin_nonneg (a b : ℕ) :
    0 ≤ centeredBridgeEnergyMixedMomentAtOrigin a b := by
  apply div_nonneg _ (by positivity)
  exact integral_nonneg_of_ae
    ((ae_quadraticRingCenteredBridgeEnergyLaw_nonneg le_rfl zero_lt_one).mono fun _ hx ↦ pow_nonneg hx _)

theorem ae_incrementBlockMassSecondOrder_eq_markedObservation (m k : ℕ)
    (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ᵐ P ∂rightPointwiseEigenlineKernel (m+1) k z,
      ringBlockMassSecondOrderObservation k ((m+2:ℕ):ℝ) (pinnedIncrementEquiv k (markedLogMassProfile P)) =
        markedBlockMassSecondOrderObservation P := by
  filter_upwards [ae_normalizedProfileBlockMass_markedLogMassProfile_eq (m+1) k hk z hz] with P hP
  simp only [ringBlockMassSecondOrderObservation,markedBlockMassSecondOrderObservation,
    ContinuousLinearEquiv.symm_apply_apply,hP]

theorem integrable_and_integral_markedBlockMassSecondOrderMixedPower_rightKernel
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1) (a b : ℕ) :
    let κ := rightPointwiseEigenlineKernel (m+1) k z
    let T (y : RingIncrements (k+1)) := ringBlockMassSecondOrderObservation k ((m+2:ℕ):ℝ) y
    (0 ≤ᵐ[κ] markedBlockMassSecondOrderMixedPower a b) ∧
      Integrable (markedBlockMassSecondOrderMixedPower a b) κ ∧
      (∫ P, markedBlockMassSecondOrderMixedPower a b P ∂κ) =
      ∫ y, (T y).1^a*(T y).2^b ∂(rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))) := by
  intro κ T
  let W : ℝ := (m+2:ℕ)
  let O (y : RingIncrements (k+1)) := (T y).1^a*(T y).2^b
  let F (P : BandMatrix (m+2) (k+1)) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let G := markedBlockMassSecondOrderMixedPower (W := m+2) (ℓ := k+1) a b
  let Q := (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1)))
  have hW : 0 ≤ W := Nat.cast_nonneg _
  have hT : Measurable T := measurable_ringBlockMassSecondOrderObservation _ _
  have hO : Measurable O := (hT.fst.pow_const a).mul (hT.snd.pow_const b)
  have hF : Measurable F := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hQ : Q = κ.map F := rfl
  have hY (y : RingIncrements (k+1)) := ringBlockMassSecondOrderObservation_order k hW y
  have hO₀ (y : RingIncrements (k+1)) : 0 ≤ O y := by
    obtain ⟨h₀,h₁,_⟩ := hY y
    exact mul_nonneg (pow_nonneg (h₀.trans h₁) _) (pow_nonneg h₀ _)
  have hI : Integrable O Q := integrable_of_measurable_abs_le (M := W^(a+b)) hO fun y ↦ by
    obtain ⟨h₀,h₁,h₂⟩ := hY y
    rw [abs_of_nonneg (hO₀ y),pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (h₀.trans h₁) h₂ a)
      (pow_le_pow_left₀ h₀ (h₁.trans h₂) b) (pow_nonneg h₀ _) (pow_nonneg hW _)
  have hAe : O ∘ F =ᵐ[κ] G := by
    filter_upwards [ae_incrementBlockMassSecondOrder_eq_markedObservation m k hk z hz] with P hP
    change T (F P) = markedBlockMassSecondOrderObservation P at hP
    change (T (F P)).1^a*(T (F P)).2^b =
      (markedBlockMassSecondOrderObservation P).1^a*(markedBlockMassSecondOrderObservation P).2^b
    rw [hP]
  have hIG : Integrable (O ∘ F) κ :=
    (integrable_map_measure hO.aestronglyMeasurable hF.aemeasurable).mp (hQ ▸ hI)
  have hNonneg : 0 ≤ᵐ[κ] G := by
    filter_upwards [hAe] with P hP
    change 0 ≤ G P
    rw [← hP]
    exact hO₀ (F P)
  refine ⟨hNonneg,hIG.congr hAe,?_⟩
  exact (integral_congr_ae hAe.symm).trans
    ((integral_map hF.aemeasurable hO.aestronglyMeasurable).symm.trans (by rw [← hQ]))

theorem eventually_uniform_rightPointwiseEigenlineKernel_blockMassSecondOrder_mixedPower
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (a b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
      let G := markedBlockMassSecondOrderMixedPower a b
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧
        |(∫ P, G P ∂κ)-centeredBridgeEnergyMixedMomentAtOrigin a b| ≤ ε := by
  let F := centeredBridgeEnergyMixedMomentAtOrigin a b
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let C (n : ℕ) (z : ℂ) := |(∫ P, markedBlockMassSecondOrderMixedPower a b P
    ∂rightPointwiseEigenlineKernel (m n+1) (k n) z)-F|
  have hS (n : ℕ) : (S n).Nonempty := ⟨0,by simpa only [S,mem_ofPred_eq,norm_zero] using hr n⟩
  have hC (z : ℕ → ℂ) (hZ : ∀ n, z n ∈ S n) :
      Tendsto (fun n ↦ C n (z n)) atTop (𝓝 0) := by
    have hz (n : ℕ) : ‖z n‖ ≤ 1 := (hZ n : ‖z n‖ ≤ r n).trans (hr' n)
    have hE := tendsto_length_mul_norm_sq_of_disk (fun n ↦ show ‖z n‖ ≤ r n from hZ n) hRadius
    have h := tendsto_rightEigenline_blockMassSecondOrder_all_joint_moments m k z hk hK hz hWidth hScale hE a b
    have h' := (h.sub_const F).abs
    change Tendsto (fun n ↦ |(∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^a *
      (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).2^b
      ∂(rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) - F|)
      atTop (𝓝 (|F-F|)) at h'
    rw [sub_self,abs_zero] at h'
    refine h'.congr fun n ↦ ?_
    unfold C
    rw [(integrable_and_integral_markedBlockMassSecondOrderMixedPower_rightKernel
      (m n) (k n) (hk n) (z n) (hz n) a b).2.2]
  filter_upwards [eventually_forall_mem_of_tendsto_along_selections S hS C 0 hC (Iio ε) (Iio_mem_nhds hε)]
    with n hn z hz
  obtain ⟨h₀,hI,_⟩ := integrable_and_integral_markedBlockMassSecondOrderMixedPower_rightKernel
    (m n) (k n) (hk n) z (hz.trans (hr' n)) a b
  exact ⟨h₀,hI,(hn z hz).le⟩

end NHBandPoisson
