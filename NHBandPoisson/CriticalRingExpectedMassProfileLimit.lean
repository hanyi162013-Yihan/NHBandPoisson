module

public import NHBandPoisson.CriticalRingExpectedLogMassLimit
public import NHBandPoisson.CriticalRingMassPathLaw

/-! The mass profile seen by the normalized expected eigenpair
intensity has subsequential limits in the uniform path topology. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def ringWindowScaledMassProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  ringWindowMarkProbability (ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ))) 0)
    left U (markedRingScaledBlockMassReadout (W := W) k)

theorem ringWindowScaledMassProbability_eq_map {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) :
    ringWindowScaledMassProbability (W := W) k left U =
      (ringWindowLogMassProbability (W := W) k left U).map
        (ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ)))) :=
  (ringWindowMarkProbability_map 0 left U (measurable_markedRingLogMassPathReadout W k)
    (continuous_ringScaledBlockMassPath (Nat.succ_pos _) _).measurable).symm

set_option maxHeartbeats 6000000 in
theorem exists_comparison_ringWindowScaledMassProbability_subsequences
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 ≤ ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    let G := unitIntervalNormalizedExponentialPath (Real.sqrt ratio)
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map G
    ∃ C > (0:ℝ), ∀ left : Bool, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ProbabilityMeasure C(unitInterval, ℝ),
        Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m (ψ (φ n))+2)
          (k (ψ (φ n))) left (U (ψ (φ n)))) atTop (𝓝 R) ∧
        (R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ)) ∧
        (Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ)) ∧
        ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
          (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real S) ∧
          (Q : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((R : Measure C(unitInterval, ℝ)).real S) := by
  intro G Q
  have hA : 0 < ratio+1 := by positivity
  have hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  obtain ⟨C,hC,h⟩ := exists_comparison_ringWindowLogMassProbability_subsequences
    m k hk hK hWidth hA hScale r hr hr' hRadius U hU hSub hCount
  refine ⟨C,hC,?_⟩
  intro left ψ hψ
  obtain ⟨φ,hφ,R,hWeak,_,_,hComp⟩ := h left ψ hψ
  refine ⟨φ,hφ,R.map G,?_,?_,?_,?_⟩
  · let σ := ψ ∘ φ
    let ℓ (n : ℕ) := k (σ n)+1
    let W (n : ℕ) : ℝ := (m (σ n)+2:ℕ)
    let a (n : ℕ) := Real.sqrt ((ℓ n:ℝ)/W n)
    have hσ := (hψ.comp hφ).tendsto_atTop
    have hLen : Tendsto ℓ atTop atTop :=
      (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK).comp hσ
    have hA := (Real.continuous_sqrt.tendsto ratio).comp (hRatio.comp hσ)
    have hT := tendsto_probabilityMeasure_map_of_varying_readout hWeak
      (fun n ↦ ringScaledBlockMassPath (ℓ n) (a n)) (fun _ ↦
        (continuous_ringScaledBlockMassPath (Nat.succ_pos _) _).measurable)
      G (continuous_unitIntervalNormalizedExponentialPath _)
      (fun θ hθ _ _ hX ↦ tendsto_ringScaledBlockMassPath_of_tendsto (ℓ ∘ θ) (fun _ ↦ Nat.succ_pos _)
        (hLen.comp hθ) (hA.comp hθ) hX)
    simpa only [ringWindowScaledMassProbability_eq_map,ℓ,a,W,σ,Function.comp_apply] using hT
  all_goals
    have hBoth (S : Set C(unitInterval, ℝ)) (hS : MeasurableSet S) :
        (R.map G : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real S) ∧
          (Q : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((R.map G : Measure C(unitInterval, ℝ)).real S) := by
      have hG : Measurable G := (continuous_unitIntervalNormalizedExponentialPath _).measurable
      simp only [Q,ProbabilityMeasure.toMeasure_map,map_measureReal_apply hG hS]
      exact hComp _ (hG hS)
  · exact absolutelyContinuous_of_measureReal_le_sqrt (fun S hS ↦ (hBoth S hS).1)
  · exact absolutelyContinuous_of_measureReal_le_sqrt (fun S hS ↦ (hBoth S hS).2)
  · exact hBoth

theorem exists_calibratedOriginRingDisks_scaledMassProfile_subsequences
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 ≤ ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt ratio))
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∃ C > (0:ℝ), ∀ left : Bool, ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ProbabilityMeasure C(unitInterval, ℝ),
          Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m (ψ (φ n))+2)
            (k (ψ (φ n))) left (ball 0 (r (ψ (φ n))))) atTop (𝓝 R) ∧
          (R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ)) ∧
          (Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ)) ∧
          ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
            (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real S) ∧
            (Q : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((R : Measure C(unitInterval, ℝ)).real S) := by
  intro Q
  have hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  obtain ⟨r,hr,hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hScale hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  have hW (n : ℕ) : 0 < m n+2 := by omega
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*r n^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (4:ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h
    exact (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (Nat.succ_pos _) (hr n).1 (hr n).2).trans_eq
      (by simp only [Function.comp_apply,div_eq_mul_inv])
  exact exists_comparison_ringWindowScaledMassProbability_subsequences m k hk hK hWidth hRatio₀
    hRatio r (fun n ↦ (hr n).1) hR₁ hRadius (fun n ↦ ball 0 (r n)) (fun _ ↦ measurableSet_ball)
    (fun _ _ hz ↦ (mem_ball_zero_iff.mp hz).le) (hCount.mono fun _ hn ↦ hn.2.symm ▸ hτ)

theorem tendsto_expected_scaledMassProfileTest_of_windowLaw_tendsto
    (m k : ℕ → ℕ) (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    {τ : ℝ} (hCount : Tendsto (fun n ↦ (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
      atTop (𝓝 τ)) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (G : BoundedContinuousFunction C(unitInterval, ℝ) ℝ) :
    Tendsto (fun n ↦
      ∫ p in U n ×ˢ univ, G (markedRingScaledBlockMassReadout (k n) p.2)
        ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left)
      atTop (𝓝 (τ*∫ f, G f ∂(R : Measure C(unitInterval, ℝ)))) := by
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).continuousAt.tendsto.comp hWeak
  refine (hCount.mul h).congr fun n ↦ ?_
  exact (integral_ringWindowMark_eq_mass_mul _ left (hU n)
    (measurable_markedRingScaledBlockMassReadout _ _) G.continuous.measurable).symm

end NHBandPoisson
