module

public import NHBandPoisson.CriticalRingFiniteFourierBelowHalfOrder
public import NHBandPoisson.CriticalRingPhysicalFourierFrequencyEnergy
public import NHBandPoisson.WeightedAbsoluteSumConvergence

/-! The full expected physical spectrum converges in weighted
absolute sum for every power strictly below one. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tsum_frequencyRpow_abs_sub_ringWindowExpectedSignedMassPower_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
      (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real S))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    Tendsto (fun n ↦ ∑' j : ℤ, |(j:ℝ)|^p *
      |ringWindowExpectedSignedMassPower (m n+2) (k n+1) left (U n) j -
        (∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))|)
      atTop (𝓝 0) := by
  let q := (p+1)/2
  have hpq : p < q := by dsimp [q]; linarith only [hp']
  have hq : 0 < q := (lt_of_le_of_lt hp hpq)
  have hq' : q < 1 := by dsimp [q]; linarith only [hp']
  let f (n : ℕ) := ringWindowExpectedSignedMassPower (m n+2) (k n+1) left (U n)
  let g (j : ℤ) := ∫ f, ‖circleMassFourierCoordinate j f‖^2
    ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  have hPoint (j : ℤ) : Tendsto (fun n ↦ f n j) atTop (𝓝 (g j)) :=
    tendsto_ringWindowExpectedSignedMassPower_of_weakLimit m k hk hK left U hU hBulk hCount hWeak j
  have hL := tendsto_tsum_abs_sub_ringWindowExpectedSignedMassPower_of_weakLimit
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius left U hU hSub hCount hWeak ha hC hComp
  have hG := (hasSum_expected_ringWindowMassFourier_of_weakLimit m k hk hK left U hU hBulk
    hCount hWeak ha hC hComp).1.summable
  obtain ⟨M,_,hHigh⟩ := exists_eventually_ringWindowExpectedSignedMassPower_rpow_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount hq hq'
  refine tendsto_tsum_rpow_mul_abs_sub_of_uniform_rpow_bound
    (f := f) (g := g) (u := fun j : ℤ ↦ |(j:ℝ)|)
    (fun n j ↦ integral_nonneg fun x ↦ ringSignedMassPower_nonneg x j)
    (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun n ↦ summable_ringWindowExpectedSignedMassPower _ _ _ _) hG hPoint hL hp hpq (B := M) ?_
  filter_upwards [hHigh] with n hn
  refine ⟨summable_of_ne_finset_zero (s := ringSignedFrequencies (k n+1)) ?_,hn left⟩
  intro j hj
  simp [f,ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj]

end NHBandPoisson
