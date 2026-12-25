module

public import NHBandPoisson.MarkedPoissonNestedWindowBinomial
public import NHBandPoisson.PoissonArrivalGammaLaw

/-! Probabilities of joint radial upper-tail events converge under
conditions on a finite family of window counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem PlanarPoissonSample.ae_radialAreaArrival_ne (r : ℕ) (t : ℝ) :
    ∀ᵐ x ∂law, radialAreaArrival x r ≠ t := by
  let F (x : State) := radialAreaArrival x r
  have hF : Measurable F := (measurable_pi_apply r).comp measurable_radialAreaArrival
  have hZero : law (F ⁻¹' {t}) = 0 := by
    rw [← Measure.map_apply hF (measurableSet_singleton t), show law.map F = _ from map_law_radialAreaArrival_gamma r]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton t)
  exact measure_eq_zero_iff_ae_notMem.mp hZero

def periodicNearestRadialArrival {W L : ℕ} (b : Bool) (s : ℝ) (z : ℂ) (A : BandMatrix W L) (r : ℕ) : ℝ :=
  radialArea (periodicNearestBlockProfile b s z A r).1

theorem measurable_periodicNearestRadialArrival {W L : ℕ} (b : Bool) (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (fun A : BandMatrix W L ↦ periodicNearestRadialArrival b s z A r) :=
  continuous_radialArea.measurable.comp (measurable_fst.comp (measurable_periodicNearestBlockProfile b s z r))

def BulkPeriodicConditionedNearestArrivalTails : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ), (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        ∀ C : Set (Fin q → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
          ∀ (b : Bool) (k : ℕ) (r : Fin k → ℕ) (t : Fin k → ℝ),
            let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
            Tendsto (fun n ↦
              (cond (matrixLaw (W n) (L n)) (scaledSpectralCountVectorEvent (s n) (z n) B C)).real
                {A | ∀ i, t i ≤ periodicNearestRadialArrival b (s n) (z n) A (r i)}) atTop
              (𝓝 ((cond MarkedPoissonSample.law (poissonSpectralCountVectorEvent B C)).real
                {x | ∀ i, t i ≤ PlanarPoissonSample.radialAreaArrival (MarkedPoissonSample.forgetLocations x) (r i)}))

theorem bulkPeriodicConditionedNearestArrivalTails_of_profileCoupling
    (hCoupling : BulkPeriodicNearestProfileCountConditionedCoupling) :
    BulkPeriodicConditionedNearestArrivalTails := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos b k r t s
  obtain ⟨P, hTarget, hSource, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let E n := scaledSpectralCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let D := poissonSpectralCountVectorEvent B C
  let μ n := conditionalInputLaw (matrixLaw (W n) (L n)) (E n)
  let ν := cond MarkedPoissonSample.law D
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hNonzero : MarkedPoissonSample.law D ≠ 0 :=
    fun hn ↦ hPos.ne' (by rw [measureReal_def, hn, ENNReal.toReal_zero])
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hNonzero
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let f (n : ℕ) (A : BandMatrix (W n) (L n)) (i : Fin k) :=
    periodicNearestRadialArrival b (s n) (z n) A (r i)
  let g (x : MarkedPoissonSample.State) (i : Fin k) :=
    PlanarPoissonSample.radialAreaArrival (MarkedPoissonSample.forgetLocations x) (r i)
  let U n := {A | ∀ i, t i ≤ f n A i}
  let V := {x | ∀ i, t i ≤ g x i}
  have hF (n : ℕ) (i : Fin k) : Measurable (fun A ↦ f n A i) :=
    measurable_periodicNearestRadialArrival b (s n) (z n) (r i)
  have hG (i : Fin k) : Measurable (fun x ↦ g x i) :=
    (measurable_pi_apply _).comp (PlanarPoissonSample.measurable_radialAreaArrival.comp
      MarkedPoissonSample.measurable_forgetLocations)
  have hU n : MeasurableSet (U n) := by
    rw [show U n = ⋂ i, {A | t i ≤ f n A i} by ext A; simp [U]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hF n i)
  have hV : MeasurableSet V := by
    rw [show V = ⋂ i, {x | t i ≤ g x i} by ext x; simp [V]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hG i)
  have hNe (i : Fin k) : ∀ᵐ p ∂P, g (τ p) i ≠ t i := by
    have he : ∀ᵐ x ∂MarkedPoissonSample.law, g x i ≠ t i := ae_of_ae_map
      MarkedPoissonSample.measurable_forgetLocations.aemeasurable
      (MarkedPoissonSample.map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_radialAreaArrival_ne (r i) (t i))
    have heν : ∀ᵐ x ∂ν, g x i ≠ t i := cond_absolutelyContinuous.ae_le he
    have hMap : P.map τ = ν := hTarget
    exact ae_of_ae_map hτ.aemeasurable (hMap.symm ▸ heν)
  have hAgree : ∀ᵐ p ∂P, ∀ᶠ n in atTop, (p ∈ π n ⁻¹' U n ↔ p ∈ τ ⁻¹' V) := by
    filter_upwards [hAS, ae_all_iff.mpr hNe] with p hp hNot
    have hEach (i : Fin k) : ∀ᶠ n in atTop, ((t i ≤ f n (π n p) i) ↔ t i ≤ g (τ p) i) := by
      have hRank := tendsto_pi_nhds.mp hp.1.fst_nhds (r i)
      have hSide := tendsto_pi_nhds.mp hRank b
      have hConv : Tendsto (fun n ↦ f n (π n p) i) atTop (𝓝 (g (τ p) i)) :=
        (continuous_radialArea.tendsto _).comp hSide.fst_nhds
      rcases lt_or_gt_of_ne (hNot i) with hlt | hgt
      · filter_upwards [(tendsto_order.mp hConv).2 _ hlt] with n hn
        exact iff_of_false (not_le_of_gt hn) (not_le_of_gt hlt)
      · filter_upwards [(tendsto_order.mp hConv).1 _ hgt] with n hn
        exact iff_of_true hn.le hgt.le
    filter_upwards [eventually_all.mpr hEach] with n hn
    exact forall_congr' hn
  have hProb : Tendsto (fun n ↦ P.real (π n ⁻¹' U n)) atTop (𝓝 (P.real (τ ⁻¹' V))) := by
    have he := tendsto_setIntegral_of_ae_eventually_mem_iff P (fun _ ↦ measurable_const (a := (1 : ℝ)))
      (fun n ↦ hπ n (hU n)) (hτ hV) zero_le_one (fun _ _ ↦ by simp)
      (hAgree.mono fun _ hp ↦ ⟨tendsto_const_nhds, hp⟩)
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using he
  have hProbₙ (n : ℕ) : P.real (π n ⁻¹' U n) = (μ n).real (U n) := by
    rw [measureReal_def, ← Measure.map_apply (hπ n) (hU n), hSource n]
    rfl
  have hProb₀ : P.real (τ ⁻¹' V) = ν.real V := by
    rw [measureReal_def, ← Measure.map_apply hτ hV, hTarget]
    rfl
  simp only [hProbₙ, hProb₀] at hProb
  have hWindow :
      ∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (E n) := by
    have hPosAS : ∀ᵐ p ∂P, ∀ᶠ n in atTop, p.2 n ∈ E n := by
      filter_upwards [hAS] with p hp
      filter_upwards [hp.2.2] with n hn
      change (fun i ↦ scaledBandWindowCount (s n) (z n) (B i) (p.2 n)) ∈ C
      rw [funext hn]
      exact hp.2.1
    have hAvoid (n : ℕ) : ∀ᵐ p ∂P, matrixLaw (W n) (L n) (E n) = 0 → p.2 n ∉ E n := by
      by_cases hn : matrixLaw (W n) (L n) (E n) = 0
      · have hNull : μ n (E n) = 0 := by
          change conditionalInputLaw (matrixLaw (W n) (L n)) (E n) (E n) = 0
          rw [conditionalInputLaw, ite_eq_left hn, hn]
        have hMap : P.map (π n) = μ n := hSource n
        have hNo : ∀ᵐ A ∂μ n, A ∉ E n := measure_eq_zero_iff_ae_notMem.mp hNull
        exact (ae_of_ae_map (hπ n).aemeasurable (hMap.symm ▸ hNo)).mono (fun _ hp _ ↦ hp)
      · exact ae_of_all _ (fun _ hp ↦ (hn hp).elim)
    obtain ⟨p, hNo, hYes⟩ := ((ae_all_iff.mpr hAvoid).and hPosAS).exists
    filter_upwards [hYes] with n hn
    exact ENNReal.toReal_pos (fun h ↦ hNo n h hn) (measure_ne_top _ _)
  apply hProb.congr'
  filter_upwards [hWindow] with n hn
  have he : matrixLaw (W n) (L n) (E n) ≠ 0 :=
    fun hz ↦ hn.ne' (by rw [measureReal_def, hz, ENNReal.toReal_zero])
  change (μ n).real (U n) = (cond (matrixLaw (W n) (L n)) (E n)).real (U n)
  change (conditionalInputLaw (matrixLaw (W n) (L n)) (E n)).real (U n) = _
  rw [conditionalInputLaw, ite_eq_right he]

end NHBandPoisson
