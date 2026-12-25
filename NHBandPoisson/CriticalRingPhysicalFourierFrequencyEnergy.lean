module

public import NHBandPoisson.CriticalRingFourierHalfOrderDivergence
public import NHBandPoisson.CriticalRingExpectedFourierSpectrum

/-! The expected finite Fourier energy weighted by absolute
frequency diverges throughout the critical near-origin regime. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_ringWindowExpectedSignedMassPower_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (j : ℤ) :
    Tendsto (fun n ↦ ringWindowExpectedSignedMassPower (m n+2) (k n+1) left (U n) j)
      atTop (𝓝 (∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))) := by
  have h := tendsto_integral_ringWindowPhysicalMassFourierFamily_of_weakLimit m k hk hK left U hU
    hBulk hCount hWeak (fun _ : Unit ↦ j) ((continuous_apply ()).norm.fun_pow 2)
  refine h.congr' ?_
  filter_upwards [eventually_mem_ringSignedFrequencies
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK) j] with n hn
  simp only [ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_left hn,blockMassVectorFourierFamily]

def ringWindowExpectedFourierFrequencyEnergy (W L : ℕ) (left : Bool) (U : Set ℂ) : ℝ :=
  ∑' j : ℤ, |(j:ℝ)| * ringWindowExpectedSignedMassPower W L left U j

set_option maxHeartbeats 2300000 in
theorem tendsto_ringWindowExpectedFourierFrequencyEnergy_atTop
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    Tendsto (fun n ↦ ringWindowExpectedFourierFrequencyEnergy (m n+2) (k n+1) left (U n)) atTop atTop := by
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  obtain ⟨C,hC,hComp⟩ := exists_comparison_ringWindowScaledMassProbability_subsequences
    m k hk hK hWidth hRatio₀.le hRatio r hr hr' hRadius U hU hSub hCount
  let f (n : ℕ) (j : ℤ) := |(j:ℝ)| * ringWindowExpectedSignedMassPower (m n+2) (k n+1) left (U n) j
  have hf (n : ℕ) (j : ℤ) : 0 ≤ f n j :=
    mul_nonneg (abs_nonneg _) (integral_nonneg fun x ↦ ringSignedMassPower_nonneg x j)
  have hfSum (n : ℕ) : Summable (f n) := by
    refine summable_of_ne_finset_zero (s := ringSignedFrequencies (k n+1)) fun j hj ↦ ?_
    simp [f,ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj]
  apply Filter.tendsto_atTop.mpr
  intro D
  by_contra hD
  change ¬∀ᶠ n in atTop, D ≤ (∑' j, f n j) at hD
  have hBad : ∃ᶠ n in atTop, (∑' j, f n j) < D := by
    simpa only [not_le] using Filter.not_eventually.mp hD
  obtain ⟨ψ,hψ,hψBad⟩ := extraction_of_frequently_atTop hBad
  obtain ⟨φ,hφ,R,hWeak,_,_,hBoth⟩ := hComp left ψ hψ
  let σ := ψ ∘ φ
  let g (j : ℤ) := |(j:ℝ)| * ∫ f, ‖circleMassFourierCoordinate j f‖^2
    ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
  have hσ := (hψ.comp hφ).tendsto_atTop
  have hNeg : ¬ Summable g := not_summable_ringWindowMassFourierFrequencyEnergy_of_weakLimit
    (m ∘ σ) (k ∘ σ) (fun n ↦ hk (σ n)) (hK.comp hσ) left (U ∘ σ)
    (fun n ↦ hU (σ n)) (hσ.eventually hBulk) (hσ.eventually hCount) hWeak
    (Real.sqrt_pos.mpr hRatio₀) hC (fun E hE ↦ (hBoth E hE).1)
  obtain ⟨s,hs⟩ : ∃ s : Finset ℤ, D < ∑ j ∈ s, g j := by
    by_contra! h
    apply hNeg
    exact summable_of_sum_le (fun j ↦ mul_nonneg (abs_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)) h
  have hPoint (j : ℤ) : Tendsto (fun n ↦ f (σ n) j) atTop (𝓝 (g j)) :=
    (tendsto_ringWindowExpectedSignedMassPower_of_weakLimit
      (m ∘ σ) (k ∘ σ) (fun n ↦ hk (σ n)) (hK.comp hσ) left (U ∘ σ)
      (fun n ↦ hU (σ n)) (hσ.eventually hBulk) (hσ.eventually hCount) hWeak j).const_mul |(j:ℝ)|
  have hPart := tendsto_finsetSum s (fun j _ ↦ hPoint j)
  obtain ⟨n,hn⟩ := (hPart.eventually (Ioi_mem_nhds hs)).exists
  have hUpper := (hfSum (σ n)).sum_le_tsum s (fun j _ ↦ hf (σ n) j)
  exact (not_lt_of_ge (hn.trans_le hUpper).le) (hψBad (φ n))

theorem exists_calibratedOriginRingDisks_fourierFrequencyEnergy_atTop
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∀ left : Bool,
        Tendsto (fun n ↦ ringWindowExpectedFourierFrequencyEnergy (m n+2) (k n+1) left (ball 0 (r n)))
          atTop atTop := by
  have hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  obtain ⟨r,hr,hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hScale hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  intro left
  have hW (n : ℕ) : 0 < m n+2 := by omega
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*r n^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (4:ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h
    exact (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (Nat.succ_pos _) (hr n).1 (hr n).2).trans_eq
      (by simp only [Function.comp_apply,div_eq_mul_inv])
  exact tendsto_ringWindowExpectedFourierFrequencyEnergy_atTop
    m k hk hK hWidth hRatio₀ hRatio r (fun n ↦ (hr n).1) hR₁ hRadius left
    (fun n ↦ ball 0 (r n)) (fun _ ↦ measurableSet_ball) (fun _ _ hz ↦ (mem_ball_zero_iff.mp hz).le)
    (hCount.mono fun _ hn ↦ hn.2.symm ▸ hτ)

def ringSignedMassFrequencyEnergy {L : ℕ} (x : Fin L → ℝ) : ℝ :=
  ∑ j ∈ ringSignedFrequencies L, |(j:ℝ)| * ringSignedMassPower x j

theorem integral_ringSignedMassFrequencyEnergy_eq_mass_mul {W L : ℕ} [NeZero L]
    (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) :
    (∫ p in U ×ˢ univ, ringSignedMassFrequencyEnergy (scaledPhysicalBlockMass p.2)
      ∂orientedRingEigenpairCountingMeasure W L left) =
      (expectedSpectrum (matrixLaw W L)).real U * ringWindowExpectedFourierFrequencyEnergy W L left U := by
  let μ := (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))
  have hI (j : ℤ) : Integrable (fun x : Fin L → ℝ ↦ ringSignedMassPower x j) μ := by
    apply Integrable.of_bound (continuous_ringSignedMassPower j).aestronglyMeasurable 1
    filter_upwards [ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one W L left U j] with x hx
    rw [Real.norm_of_nonneg (ringSignedMassPower_nonneg x j)]
    by_cases h : j ∈ ringSignedFrequencies L
    · rw [ringSignedMassPower,ite_eq_left h]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (one_pow 2)
    · simp [ringSignedMassPower,ite_eq_right h]
  have hG : Continuous (ringSignedMassFrequencyEnergy (L := L)) :=
    continuous_finsetSum _ fun j _ ↦ (continuous_ringSignedMassPower j).const_mul _
  rw [integral_ringWindowMark_eq_mass_mul (0:Fin L → ℝ) left hU
    (measurable_scaledPhysicalBlockMass W L) hG.measurable]
  congr 1
  change (∫ x, ringSignedMassFrequencyEnergy x ∂μ) = _
  unfold ringSignedMassFrequencyEnergy ringWindowExpectedFourierFrequencyEnergy
  rw [tsum_eq_sum (s := ringSignedFrequencies L) (fun j hj ↦ by
    simp [ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj])]
  rw [integral_finsetSum _ (fun j _ ↦ (hI j).const_mul |(j:ℝ)|)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_const_mul _ _

theorem exists_calibratedOriginRingDisks_expectedFourierFrequencyEnergy_atTop
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∀ left : Bool,
        Tendsto (fun n ↦ ∫ p in ball 0 (r n) ×ˢ univ, ringSignedMassFrequencyEnergy (scaledPhysicalBlockMass p.2)
          ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left) atTop atTop := by
  obtain ⟨r,hr,hCount,h⟩ := exists_calibratedOriginRingDisks_fourierFrequencyEnergy_atTop
    m k hk hK hWidth hRatio₀ hRatio hτ hτ'
  refine ⟨r,hr,hCount,fun left ↦ ((h left).const_mul_atTop hτ).congr' ?_⟩
  filter_upwards [hCount] with n hn
  rw [integral_ringSignedMassFrequencyEnergy_eq_mass_mul left measurableSet_ball,hn.2]

end NHBandPoisson
