module

public import NHBandPoisson.CriticalRingExpectedGridFourierMoments
public import NHBandPoisson.CriticalRingFourierPowerPositivity
public import NHBandPoisson.PositiveIntegralFromReverseComparison

/-! A fixed nonconstant mode has uniformly positive expected
physical energy in critical spectral windows of positive limiting count. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_pos_circleMassFourierPower_lower_of_reference_comparison {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) {j : ℤ} (hj : j ≠ 0) :
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a)
    ∃ c > (0:ℝ), ∀ R : ProbabilityMeasure C(unitInterval, ℝ),
      (∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
        (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real E)) →
      (∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
        (Q : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt ((R : Measure C(unitInterval, ℝ)).real E)) →
      c ≤ ∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)) := by
  intro Q
  let G (f : C(UnitAddCircle, ℝ)) : ℝ := ‖circleMassFourierCoordinate j f‖^2
  let F := G ∘ ringPeriodicPath
  have hG : Continuous G := (continuous_circleMassFourierCoordinate j).norm.fun_pow 2
  have hF : Continuous F := hG.comp continuous_ringPeriodicPath
  have hE : {f | 0 < F f} = {f | circleMassFourierCoordinate j (ringPeriodicPath f) ≠ 0} := by
    ext f
    change 0 < ‖circleMassFourierCoordinate j (ringPeriodicPath f)‖^2 ↔
      circleMassFourierCoordinate j (ringPeriodicPath f) ≠ 0
    rw [sq_pos_iff,norm_ne_zero_iff]
  have hp : 0 < (Q : Measure C(unitInterval, ℝ)) {f | 0 < F f} :=
    hE ▸ measure_nonzero_circleMassFourierCoordinate_normalizedBridge_pos ha hj
  obtain ⟨c,hc,h⟩ := exists_pos_integral_lower_of_reverse_sqrt_comparison
    (Q : Measure C(unitInterval, ℝ)) hF.measurable (fun f ↦ sq_nonneg _) hp hC
  refine ⟨c,hc,?_⟩
  intro R hUpper hLower
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hUpper 2).1
  have hI : Integrable F (R : Measure C(unitInterval, ℝ)) := by
    refine ((hN.add (integrable_const 1)).const_mul 18).mono' hF.aestronglyMeasurable ?_
    apply ae_of_all
    intro f
    change ‖‖circleMassFourierCoordinate j (ringPeriodicPath f)‖^2‖ ≤ 18*(‖f‖^2+1)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hB := (norm_circleMassFourierCoordinate_le j (ringPeriodicPath f)).trans
      (add_le_add (norm_ringPeriodicPath_le f) le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans (by nlinarith [sq_nonneg (3*‖f‖-1)])
  change c ≤ ∫ f, G f ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
  rw [ProbabilityMeasure.toMeasure_map,integral_map continuous_ringPeriodicPath.measurable.aemeasurable
    hG.aestronglyMeasurable]
  exact h _ hI hLower

set_option maxHeartbeats 2000000 in
theorem exists_eventually_expected_ringWindowPhysicalMassFourierPower_lower
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    {τ : ℝ} (hτ : 0 < τ)
    (hCount : Tendsto (fun n ↦ (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) atTop (𝓝 τ))
    {j : ℤ} (hj : j ≠ 0) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      c ≤ ∫ p in U n ×ˢ univ, ‖blockMassVectorFourierCoordinate j (scaledPhysicalBlockMass p.2)‖^2
        ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left := by
  let F (n : ℕ) (left : Bool) :=
    ∫ p in U n ×ˢ univ, ‖blockMassVectorFourierCoordinate j (scaledPhysicalBlockMass p.2)‖^2
      ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left
  have hPos := hCount.eventually (Ioi_mem_nhds hτ)
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  obtain ⟨C,hC,hComp⟩ := exists_comparison_ringWindowScaledMassProbability_subsequences
    m k hk hK hWidth hRatio₀.le hRatio r hr hr' hRadius U hU hSub hPos
  obtain ⟨d,hd,hD⟩ := exists_pos_circleMassFourierPower_lower_of_reference_comparison
    (Real.sqrt_pos.mpr hRatio₀) hC hj
  let c := τ*d/2
  have hc : 0 < c := div_pos (mul_pos hτ hd) zero_lt_two
  refine ⟨c,hc,?_⟩
  have hEach (left : Bool) : ∀ᶠ n in atTop, c ≤ F n left := by
    by_contra h
    have hBad : ∃ᶠ n in atTop, F n left < c := by
      simpa only [not_le] using Filter.not_eventually.mp h
    obtain ⟨ψ,hψ,hψBad⟩ := extraction_of_frequently_atTop hBad
    obtain ⟨φ,hφ,R,hWeak,_,_,hBoth⟩ := hComp left ψ hψ
    let σ := ψ ∘ φ
    have hσ := (hψ.comp hφ).tendsto_atTop
    have hLim : Tendsto (fun n ↦ F (σ n) left) atTop
        (𝓝 (τ*∫ f, ‖circleMassFourierCoordinate j f‖^2
          ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))) :=
      tendsto_expected_ringWindowPhysicalMassFourierPower_of_weakLimit
        (m ∘ σ) (k ∘ σ) (fun n ↦ hk (σ n)) (hK.comp hσ) left
        (U ∘ σ) (fun n ↦ hU (σ n)) (hσ.eventually hBulk) hτ (hCount.comp hσ) hWeak j 2
    have hLow := hD R (fun E hE ↦ (hBoth E hE).1) (fun E hE ↦ (hBoth E hE).2)
    have hUp := le_of_tendsto hLim (Eventually.of_forall fun n ↦ (hψBad (φ n)).le)
    have hMul := mul_le_mul_of_nonneg_left hLow hτ.le
    change _ ≤ τ*d/2 at hUp
    linarith only [hMul,hUp,mul_pos hτ hd]
  filter_upwards [hEach false,hEach true] with n hf ht left
  cases left
  · exact hf
  · exact ht

theorem exists_calibratedOriginRingDisks_expectedPhysicalMassFourierPower_lower
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∀ j : ℤ, j ≠ 0 → ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
        c ≤ ∫ p in ball 0 (r n) ×ˢ univ, ‖blockMassVectorFourierCoordinate j (scaledPhysicalBlockMass p.2)‖^2
          ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left := by
  have hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  obtain ⟨r,hr,hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hScale hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  intro j hj
  have hW (n : ℕ) : 0 < m n+2 := by omega
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*r n^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (4:ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h
    exact (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (Nat.succ_pos _) (hr n).1 (hr n).2).trans_eq
      (by simp only [Function.comp_apply,div_eq_mul_inv])
  exact exists_eventually_expected_ringWindowPhysicalMassFourierPower_lower
    m k hk hK hWidth hRatio₀ hRatio r (fun n ↦ (hr n).1) hR₁ hRadius
    (fun n ↦ ball 0 (r n)) (fun _ ↦ measurableSet_ball) (fun _ _ hz ↦ (mem_ball_zero_iff.mp hz).le)
    hτ (tendsto_const_nhds.congr' (hCount.mono fun _ hn ↦ hn.2.symm)) hj

end NHBandPoisson
