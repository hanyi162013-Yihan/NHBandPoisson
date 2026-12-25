module

public import NHBandPoisson.CriticalRingMicroscopicLogMoments
public import NHBandPoisson.RingWindowMarkedIntegrability

/-! The microscopic log moment bounds hold uniformly in the spectral
window and for physical eigenlines in both orientations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem exists_eventually_uniform_integral_abs_scaledLogMassEdge_pow_rightKernel_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0)) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n → ∀ j : Fin (k n+1),
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
      let G (M : BandMatrix (m n+2) (k n+1)) :=
        |ringScaledLogMassEdge ((m n+2:ℕ):ℝ) j (scaledPhysicalBlockMass M)|^p
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧ (∫ M, G M ∂κ) ≤ C := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let Q (n : ℕ) (z : ℂ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements (L n)))
  let X (n : ℕ) (j : Fin (L n)) (y : RingIncrements (L n)) := |ringScaledLogIncrementCoordinate (W n) j y|^p
  let V (n : ℕ) (z : ℂ) := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (L n) ↦ ∫ y, X n j y ∂Q n z)
  have hS (n : ℕ) : (S n).Nonempty := ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
  have hAll (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) : ∃ C : ℝ, ∀ᶠ n in atTop, V n (z n) ≤ C := by
    have hOne (n : ℕ) : ‖z n‖ ≤ 1 := (show ‖z n‖ ≤ r n from hz n).trans (hr' n)
    have hE := tendsto_length_mul_norm_sq_of_disk (fun n ↦ show ‖z n‖ ≤ r n from hz n) hRadius
    have hq : Tendsto (fun n ↦ ‖z n‖^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hE
      exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_pos (k n))
    have hBulk := (hq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1-(1/2:ℝ)))).mono fun _ h ↦ h.le
    have hE' := (hE.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    obtain ⟨C,_,h⟩ := exists_eventually_integral_abs_scaledLogIncrement_pow_rightEigenline_le
      m k z hk hOne hWidth hBulk hA zero_le_one hRatio hE' p
    refine ⟨C,h.mono fun n hn ↦ Finset.sup'_le _ _ fun j _ ↦ ?_⟩
    exact (hn j).2
  obtain ⟨C,hC⟩ := exists_eventually_forall_mem_le_of_along_selections S hS V hAll
  obtain ⟨_,_,hOuter⟩ := exists_rightEigenline_outerLogMoment_le hA
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hC,hRatio,hWidth.eventually_ge_atTop ((384:ℝ)^2)] with n hn hrn hLarge z hz j κ G
  let T (M : BandMatrix (m n+2) (L n)) := pinnedIncrementEquiv (k n) (markedLogMassProfile M)
  have hT : Measurable T := (pinnedIncrementEquiv (k n)).continuous.measurable.comp measurable_markedLogMassProfile
  have hX : Measurable (X n j) :=
    ((continuous_abs.measurable.comp (measurable_ringScaledLogIncrementCoordinate _ _))).pow_const _
  have hQ : Q n z = κ.map T := rfl
  have hXI : Integrable (X n j) (Q n z) :=
    (hOuter (m n) (k n) (hk n) z (hz.trans (hr' n)) hLarge hrn j p).1
  have hEq : G =ᵐ[κ] X n j ∘ T := by
    filter_upwards [ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at
      (m n) (k n) (hk n) z j] with M hM
    exact congrArg (fun t : ℝ ↦ |t|^p) hM
  have hI := (integrable_map_measure hX.aestronglyMeasurable hT.aemeasurable).mp (hQ ▸ hXI)
  refine ⟨ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _,hI.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq]
  change (∫ M, X n j (T M) ∂κ) ≤ _
  rw [← integral_map hT.aemeasurable hX.aestronglyMeasurable,← hQ]
  exact (Finset.le_sup' (s := Finset.univ) (fun i ↦ ∫ y, X n i y ∂Q n z) (Finset.mem_univ j)).trans
    ((hn z hz).trans (le_max_left _ _))

set_option maxHeartbeats 7000000 in
theorem exists_eventually_integral_abs_ringWindowPhysicalLogEdge_pow_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (p : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ (left : Bool) (j : Fin (k n+1)),
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      let G (x : Fin (k n+1) → ℝ) := |ringScaledLogMassEdge ((m n+2:ℕ):ℝ) j x|^p
      Integrable G P ∧ (∫ x, G x ∂P) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_eventually_uniform_integral_abs_scaledLogMassEdge_pow_rightKernel_le
    m k hk hWidth hA hRatio r hr hr' hRadius p
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hCount] with n hn hPos left j P G
  let W := m n+2
  let L := k n+1
  let T := scaledPhysicalBlockMass (W := W) (L := L)
  let ν := orientedRingEigenpairCountingMeasure W L left
  let D := U n ×ˢ (univ : Set (BandMatrix W L))
  have hT : Measurable T := measurable_scaledPhysicalBlockMass W L
  have hG : Measurable G :=
    (continuous_abs.measurable.comp (measurable_ringScaledLogMassEdge _ _)).pow_const _
  have hWin := integrable_and_integral_countingMeasure_le_of_pointwise_nonnegative (hk n)
    (hU n) (hSub n) (hG.comp hT) hC.le (fun z hz ↦ hn z hz j)
  have hBnd : IntegrableOn (G ∘ T ∘ Prod.snd) D ν ∧ (∫ a in D, G (T a.2) ∂ν) ≤ C*ν.real D := by
    cases left
    · exact hWin.1
    · exact hWin.2
  have hMass : ν.real D = (expectedSpectrum (matrixLaw W L)).real (U n) := by
    rw [measureReal_def,measureReal_def]
    have hEq : ν D = expectedSpectrum (matrixLaw W L) (U n) := by
      cases left
      · exact rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
      · exact leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
    rw [hEq]
  exact integrable_and_integral_ringWindowMarkProbability_le 0 left (hU n) hPos
    hT hG hBnd.1 (hMass ▸ hBnd.2)

end NHBandPoisson
