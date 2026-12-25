module

public import NHBandPoisson.CriticalRingExpectedMassProfileLimit
public import NHBandPoisson.CriticalRingMassMoments
public import NHBandPoisson.NormalizedMassJointMomentReadout
public import NHBandPoisson.RingWindowMarkedIntegrability
public import NHBandPoisson.WeakMeasureUniformMoment

/-! The normalized expected mass-profile distribution has convergent
mixed grid moments along all of its weakly convergent subsequences. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ringBlockMassJointMomentReadout_nonneg (ℓ a b c : ℕ) (f : C(unitInterval, ℝ)) :
    0 ≤ ringBlockMassJointMomentReadout ℓ a b c f := by
  have h := ringPathSiteMean_mono (ℓ := ℓ) (f := 0) (g := f^2) (fun t ↦ by
    change 0 ≤ (f t)^2
    exact sq_nonneg _)
  rw [map_zero] at h
  unfold ringBlockMassJointMomentReadout ringBlockMassStatistics
  exact mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg h _))
    (pow_nonneg (Real.exp_nonneg _) _)

theorem unitIntervalMassJointMomentReadout_nonneg (a b c : ℕ) (f : C(unitInterval, ℝ)) :
    0 ≤ unitIntervalMassJointMomentReadout a b c f := by
  have h := unitIntervalPathMean_mono (f := 0) (g := f^2) (fun t ↦ by
    change 0 ≤ (f t)^2
    exact sq_nonneg _)
  rw [map_zero] at h
  unfold unitIntervalMassJointMomentReadout unitIntervalMassStatistics
  exact mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg h _))
    (pow_nonneg (Real.exp_nonneg _) _)

theorem ringBlockMassJointMomentReadout_double_degree (ℓ a b c : ℕ) (f : C(unitInterval, ℝ)) :
    ringBlockMassJointMomentReadout ℓ (a*2) (b*2) (c*2) f =
      (ringBlockMassJointMomentReadout ℓ a b c f)^2 := by
  simp only [ringBlockMassJointMomentReadout,pow_mul,mul_pow]

theorem exists_eventually_integral_ringWindowGridJointMoment_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (a b c : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ))
      let F := ringBlockMassJointMomentReadout (k n+1) a b c
      Integrable F P ∧ (∫ f, F f ∂P) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_eventually_countingMeasure_critical_jointMoment_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius a b c
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hCount] with n hn hPos left
  let W := m n+2
  let L := k n+1
  let H := markedRingScaledBlockMassReadout (W := W) (k n)
  let G := ringBlockMassJointMomentReadout L a b c
  let μ := orientedRingEigenpairCountingMeasure W L left
  let D := U n ×ˢ (univ : Set (BandMatrix W L))
  let f₀ := ringScaledBlockMassPath L (Real.sqrt ((L:ℝ)/(W:ℝ))) 0
  have hWin := hn (U n) (hU n) (hSub n)
  have hBnd : IntegrableOn (G ∘ H ∘ Prod.snd) D μ ∧ (∫ p in D, G (H p.2) ∂μ) ≤ C*μ.real D := by
    cases left
    · exact hWin.1
    · exact hWin.2
  have hMass : μ.real D = (expectedSpectrum (matrixLaw W L)).real (U n) := by
    rw [measureReal_def,measureReal_def]
    have hEq : μ D = expectedSpectrum (matrixLaw W L) (U n) := by
      cases left
      · exact rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
      · exact leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
    rw [hEq]
  exact integrable_and_integral_ringWindowMarkProbability_le f₀ left (hU n) hPos
    (measurable_markedRingScaledBlockMassReadout _ _)
    (continuous_ringBlockMassJointMomentReadout _ _ _ _).measurable hBnd.1
    (hMass ▸ hBnd.2)

set_option maxHeartbeats 9500000 in
theorem tendsto_integral_ringWindowGridJointMoment_of_weakLimit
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
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hComp : ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
      (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath s) : Measure C(unitInterval, ℝ)).real S))
    (a b c : ℕ) :
    Tendsto (fun n ↦ ∫ f, ringBlockMassJointMomentReadout (k n+1) a b c f
      ∂(ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ)))
      atTop (𝓝 (∫ f, unitIntervalMassJointMomentReadout a b c f ∂(R : Measure C(unitInterval, ℝ)))) := by
  let X := C(unitInterval, ℝ)
  let P (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)
  let L (n : ℕ) := k n+1
  let F (n : ℕ) := ringBlockMassJointMomentReadout (L n) a b c
  let G := unitIntervalMassJointMomentReadout a b c
  let J (x : ℝ) := max 0 x
  have hJ : Continuous J := continuous_const.max continuous_id
  have hF (n : ℕ) : Measurable (F n) := (continuous_ringBlockMassJointMomentReadout _ _ _ _).measurable
  have hG : Continuous G := continuous_unitIntervalMassJointMomentReadout _ _ _
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hLaw := tendsto_probabilityMeasure_map_of_varying_readout hWeak F hF G hG
    (fun ψ hψ _ _ hf ↦ tendsto_ringBlockMassJointMomentReadout_of_tendsto (L ∘ ψ)
      (fun _ ↦ Nat.succ_pos _) (hL.comp hψ) hf a b c)
  have hGDom : ∀ᵐ f ∂(R : Measure X), G f ≤ ‖f‖^(a+b+c) := by
    have hAC := absolutelyContinuous_of_measureReal_le_sqrt hComp
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one : Measure X)
    let T := unitIntervalNormalizedExponentialPath s
    let D : Set X := {f | G f ≤ ‖f‖^(a+b+c)}
    have hD : MeasurableSet D := measurableSet_le hG.measurable (continuous_norm.measurable.pow_const _)
    have hT := (continuous_unitIntervalNormalizedExponentialPath s).measurable
    apply hAC.ae_le
    change ∀ᵐ f ∂Q.map T, f ∈ D
    exact (ae_map_iff hT.aemeasurable hD).mpr (ae_of_all _ fun f ↦
      (unitIntervalMassJointMomentReadout_bounds a b c (T f)
        (fun t ↦ (unitIntervalNormalizedExponentialPath_pos s f t).le)
        (unitIntervalPathMean_normalizedExponentialPath s f)).2)
  have hGInt : Integrable G (R : Measure X) := by
    have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison hs hC R hComp (a+b+c)).1
    refine hN.mono' hG.aestronglyMeasurable (hGDom.mono fun f hf ↦ ?_)
    rw [Real.norm_of_nonneg (unitIntervalMassJointMomentReadout_nonneg a b c f)]
    exact hf
  have hJF (n : ℕ) : J ∘ F n = F n := funext fun f ↦
    max_eq_right (ringBlockMassJointMomentReadout_nonneg _ _ _ _ _)
  have hJG : J ∘ G = G := funext fun f ↦ max_eq_right (unitIntervalMassJointMomentReadout_nonneg _ _ _ _)
  have hJInt : Integrable J (R.map G : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hJ.aestronglyMeasurable hG.measurable.aemeasurable,hJG]
    exact hGInt
  obtain ⟨C₁,_,h1⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount a b c
  obtain ⟨C₂,_,h2⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount (a*2) (b*2) (c*2)
  have hJPI : ∀ᶠ n in atTop, Integrable J ((P n).map (F n) : Measure ℝ) := by
    filter_upwards [h1] with n hn
    rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hJ.aestronglyMeasurable (hF n).aemeasurable,hJF]
    exact (hn left).1
  have hJSq : ∀ᶠ n in atTop, Integrable (fun x ↦ (J x)^2) ((P n).map (F n) : Measure ℝ) ∧
      (∫ x, (J x)^2 ∂((P n).map (F n) : Measure ℝ)) ≤ C₂ := by
    filter_upwards [h2] with n hn
    have hJ2 : Continuous (fun x ↦ (J x)^2) := hJ.pow 2
    have hEq : (fun x ↦ (J x)^2) ∘ F n = fun f ↦ (F n f)^2 := by
      funext f
      change (max 0 (F n f))^2 = _
      rw [max_eq_right (ringBlockMassJointMomentReadout_nonneg _ _ _ _ _)]
    obtain ⟨hI,hBnd⟩ := hn left
    have hD : ringBlockMassJointMomentReadout (k n+1) (a*2) (b*2) (c*2) =
        fun f ↦ (F n f)^2 := funext (ringBlockMassJointMomentReadout_double_degree _ _ _ _)
    rw [hD] at hI hBnd
    refine ⟨?_,?_⟩
    · rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hJ2.aestronglyMeasurable (hF n).aemeasurable,hEq]
      exact hI
    · rw [ProbabilityMeasure.toMeasure_map,integral_map (hF n).aemeasurable hJ2.aestronglyMeasurable]
      change (∫ f, ((fun x ↦ (J x)^2) ∘ F n) f ∂(P n : Measure X)) ≤ C₂
      rw [hEq]
      exact hBnd
  have h := tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound hLaw
    hJ (fun _ ↦ le_max_left _ _) hJInt hJPI hJSq
  have hValG : (∫ x, J x ∂(R.map G : Measure ℝ)) = ∫ f, G f ∂(R : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map hG.measurable.aemeasurable hJ.aestronglyMeasurable]
    change (∫ f, (J ∘ G) f ∂(R : Measure X)) = _
    rw [hJG]
  rw [hValG] at h
  refine h.congr fun n ↦ ?_
  rw [ProbabilityMeasure.toMeasure_map,integral_map (hF n).aemeasurable hJ.aestronglyMeasurable]
  change (∫ f, (J ∘ F n) f ∂(P n : Measure X)) = _
  rw [hJF]

theorem tendsto_expected_ringWindowGridJointMoment_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    {τ : ℝ} (hτ : 0 < τ)
    (hCount : Tendsto (fun n ↦ (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) atTop (𝓝 τ))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hComp : ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
      (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath s) : Measure C(unitInterval, ℝ)).real S))
    (a b c : ℕ) :
    Tendsto (fun n ↦ ∫ p in U n ×ˢ univ, markedRingBlockMassJointMomentReadout (k n) a b c p.2
      ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left)
      atTop (𝓝 (τ*∫ f, unitIntervalMassJointMomentReadout a b c f ∂(R : Measure C(unitInterval, ℝ)))) := by
  have hPos := hCount.eventually (Ioi_mem_nhds hτ)
  have h := tendsto_integral_ringWindowGridJointMoment_of_weakLimit m k hk hK hWidth hA hB
    hRatio r hr hr' hRadius left U hU hSub hPos hWeak hs hC hComp a b c
  refine (hCount.mul h).congr fun n ↦ ?_
  exact (integral_ringWindowMark_eq_mass_mul _ left (hU n) (measurable_markedRingScaledBlockMassReadout _ _)
    (continuous_ringBlockMassJointMomentReadout _ _ _ _).measurable).symm

end NHBandPoisson
