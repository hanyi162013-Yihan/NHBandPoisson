module

public import NHBandPoisson.SeparatedWholeSpectrumLimit
public import NHBandPoisson.JointSpectralDilationStability

/-! Limiting densities at nearby bulk centers permit each separated
full spectrum to be unfolded with the density at its own center. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

theorem complex_mul_sub_recentered (s : ℝ) (hs : s≠0) (w z a : ℂ) :
    (s:ℂ)*(w-(z+a/(s:ℂ)))=(s:ℂ)*(w-z)-a := by
  have hsC : (s:ℂ)≠0 := by exact_mod_cast hs
  field_simp
  ring

set_option maxHeartbeats 1700000 in
theorem eventually_recenteredCompactTest_mean_upper
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hMean : BulkGrowingWindowMeanUpper μ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (a : ℕ → ℂ) (R : ℕ → ℝ) (hR : ∀ n,0≤R n) (hA : ∀ n,‖a n‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) (hν : ∀ n,0<bulkMeanDensityLimit (W n) (z n))
    {b : ℂ → ℝ} (hb : Continuous b) (hbC : HasCompactSupport b)
    (hb₀ : ∀ w,0≤b w) (hb₁ : ∀ w,b w≤1) :
    ∃ C>0,∀ᶠ n in atTop,
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      let v := z n+a n/(s:ℂ)
      (∫ A,∑ j,b ((s:ℂ)*(orderedEigenvalues A j-v)) ∂μ (W n) (L n))≤C := by
  obtain ⟨C,hC,t,ht,hMean⟩ := hMean δ hδ hδ' W L hW hL hN hScale
  obtain ⟨K,hK,hBK⟩ := hbC.isBounded.subset_ball_lt 0 (0:ℂ)
  let B := ball (0:ℂ) K
  let S n := 2*R n+1+K
  have hS n : 0<S n := by linarith only [hR n,hK]
  have hSGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (S n+1)) atTop (𝓝 0) := by
    have he n : S n+1=(2*R n+1)+(K+1) := by unfold S; ring
    simp_rw [he]
    exact tendsto_poissonObservationErrorScale_add_const W (fun n ↦ W n*L n) (fun n ↦ 2*R n+1)
      (fun n ↦ by linarith only [hR n]) hGrowth (by linarith)
  refine ⟨1+C*volume.real B,by positivity,?_⟩
  filter_upwards [hMean,(tendsto_order.mp hSGrowth).2 t ht] with n hn hSmall
  intro s v
  let U := translatedWindow (a n) B
  have hU : MeasurableSet U := measurableSet_translatedWindow _ measurableSet_ball
  have hUS : U⊆closedBall (0:ℂ) (S n) :=
    translatedWindow_subset_closedBall ball_subset_closedBall (by unfold S; linarith only [hA n,hR n])
  have hM := hn (S n) (hS n) hSmall.le (z n) (hz n) U hU hUS
  have hs : s≠0 := (Real.sqrt_pos_of_pos (mul_pos (by
    exact_mod_cast (Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n)))) (hν n))).ne'
  let X (A : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z n)
  have hI : Integrable (fun A : BandMatrix (W n) (L n) ↦ ∑ j,b ((s:ℂ)*(orderedEigenvalues A j-v)))
      (μ (W n) (L n)) := by
    apply integrable_finsetSum
    intro j _
    have hM := ((measurable_orderedEigenvalues.eval (a:=j)).sub_const v).const_mul (s:ℂ)
    refine Integrable.of_bound (hb.measurable.comp hM).aestronglyMeasurable 1 (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb₀ _)]
    exact hb₁ _
  have hPoint (A : BandMatrix (W n) (L n)) :
      (∑ j,b ((s:ℂ)*(orderedEigenvalues A j-v)))≤(scaledBandWindowCount s (z n) U A:ℝ) := by
    rw [scaledBandWindowCount_cast_eq_sum]
    apply Finset.sum_le_sum
    intro j _
    change b ((s:ℂ)*(orderedEigenvalues A j-(z n+a n/(s:ℂ)))) ≤ U.indicator (fun _ ↦ (1:ℝ)) (X A j)
    rw [complex_mul_sub_recentered s hs]
    by_cases h : X A j∈U
    · rw [indicator_of_mem h]
      exact hb₁ _
    · rw [indicator_of_notMem h]
      have hOut : X A j-a n∉B := by
        intro he
        apply h
        change X A j∈translatedWindow (a n) B
        rw [translatedWindow_eq_preimage]
        exact he
      have hZ : b (X A j-a n)=0 := by
        by_contra hNZ
        exact hOut (hBK (subset_tsupport _ hNZ))
      exact hZ.le
  have hAvol : volume.real U=volume.real B := by rw [measureReal_def,measureReal_def,volume_translatedWindow _ measurableSet_ball]
  calc
    _ ≤ ∫ A,(scaledBandWindowCount s (z n) U A:ℝ) ∂μ (W n) (L n) :=
      integral_mono hI (integrable_scaledBandWindowCount_real _ _ _ hU) hPoint
    _ ≤ C*volume.real U := hM
    _ ≤ _ := by rw [hAvol]; linarith

universe u

set_option maxHeartbeats 1700000 in
theorem tendsto_jointNaturallyUnfoldedSpectralPointProcessLaw_of_separation
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hLimit : BulkSeparatedWindowPointProcessLimit.{u} μ) (hMean : BulkGrowingWindowMeanUpper μ)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {I : Type u} [Fintype I] (a : ℕ → I → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n,0≤R n) (hBounds : ∀ n i,‖a n i‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (hSep : ∀ i j,i≠j → Tendsto (fun n ↦ dist (a n i) (a n j)) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      let v (i : I) := z n+a n i/(s:ℂ)
      jointScaledBandSpectralPointProcessLaw (μ (W n) (L n))
        (fun i ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v i))) v)
      atTop (𝓝 (jointUnitPlanarPoissonLaw (I:=I))) := by
  obtain ⟨c,hc,hCν⟩ := hLower δ hδ hδ'
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let ν n := bulkMeanDensityLimit (W n) (z n)
  let s n := Real.sqrt (N n*ν n)
  let v (n : ℕ) (i : I) := z n+a n i/(s n:ℂ)
  let ν' (n : ℕ) (i : I) := bulkMeanDensityLimit (W n) (v n i)
  let r (n : ℕ) (i : I) := Real.sqrt (ν' n i/ν n)
  let M n := μ (W n) (L n)
  have hν n : 0<ν n := hc.trans_le (hCν (W n) (hW n) (z n) (hz n))
  have hJoint := tendsto_jointRecenteredSpectralPointProcessLaw_of_separation hLimit hδ hδ'
    W L hW hL hN hScale a R hR hBounds hGrowth hSep z hz hν
  have hFactors (i : I) := tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN
    (fun n ↦ 2*R n+1) (fun n ↦ by linarith only [hR n]) hGrowth z (fun n ↦ a n i) hz
    (fun n ↦ by linarith only [hR n,hBounds n i])
  have hr (i : I) : Tendsto (fun n ↦ r n i) atTop (𝓝 1) := (hFactors i).1
  have hEq n i : r n i*s n=Real.sqrt (N n*ν' n i) := (hFactors i).2 n
  have hLocalMean (i : I) (b : ℂ → ℝ) (hb : Continuous b) (hbC : HasCompactSupport b)
      (hb₀ : ∀ w,0≤b w) (hb₁ : ∀ w,b w≤1) := eventually_recenteredCompactTest_mean_upper
    hMean hδ hδ' W L hW hL hN hScale (fun n ↦ a n i) R hR (fun n ↦ hBounds n i) hGrowth z hz hν hb hbC hb₀ hb₁
  apply PlanarVagueMeasure.tendsto_of_jointLaplace jointUnitPlanarPoissonLaw_innerRegular
  intro f
  let F := jointLaplaceTestFunction f
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hJoint F
  change Tendsto (fun n ↦ ∫ p,jointLaplaceTestFunction f p ∂jointScaledBandSpectralPointProcessLaw
    (M n) (fun _ : I ↦ s n) (v n)) atTop
    (𝓝 (∫ p,jointLaplaceTestFunction f p ∂jointUnitPlanarPoissonLaw (I:=I))) at hF
  have hGap := tendsto_jointSpectralLaplace_dilation_gap W L M v (fun n _ ↦ s n) r hr hLocalMean f
  have h := hGap.add hF
  simp only [sub_add_cancel,zero_add,hEq] at h
  exact h

/-- Both the common and the separate natural unfolding factors give
independent full Poisson limits for a finite family of separated centers. -/
def BulkSeparatedFullSpectrumLimit (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    [∀ W L,IsProbabilityMeasure (μ W L)] : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),
        (∀ n,0≤R n) → (∀ n i,‖a n i‖≤R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
        (∀ i j,i≠j → Tendsto (fun n ↦ dist (a n i) (a n j)) atTop atTop) →
        ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
          let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let v (n : ℕ) (i : I) := z n+a n i/(s n:ℂ)
          Tendsto (fun n ↦ jointScaledBandSpectralPointProcessLaw (μ (W n) (L n))
            (fun _ ↦ s n) (v n)) atTop (𝓝 (jointUnitPlanarPoissonLaw (I:=I))) ∧
          Tendsto (fun n ↦ jointScaledBandSpectralPointProcessLaw (μ (W n) (L n))
            (fun i ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n i))) (v n))
            atTop (𝓝 (jointUnitPlanarPoissonLaw (I:=I)))

theorem bulkSeparatedFullSpectrumLimit_of_windows
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hLimit : BulkSeparatedWindowPointProcessLimit.{u} μ) (hMean : BulkGrowingWindowMeanUpper μ)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkSeparatedFullSpectrumLimit.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale I _ a R hR hBounds hGrowth hSep z hz
  obtain ⟨c,hc,hLowerδ⟩ := hLower δ hδ hδ'
  exact ⟨tendsto_jointRecenteredSpectralPointProcessLaw_of_separation hLimit hδ hδ'
      W L hW hL hN hScale a R hR hBounds hGrowth hSep z hz
      (fun n ↦ hc.trans_le (hLowerδ _ (hW n) _ (hz n))),
    tendsto_jointNaturallyUnfoldedSpectralPointProcessLaw_of_separation hLimit hMean hLower hδ hδ'
      W L hW hL hN hScale a R hR hBounds hGrowth hSep z hz⟩

end NHBandPoisson
