module

public import NHBandPoisson.MarkedSpectralCouplingCounts
public import NHBandPoisson.SpectralCountEventStability
public import NHBandPoisson.PlanarBorelWindowApproximation

/-! In the marked spectral coupling, fixed-count events in an
arbitrary bounded Borel window disagree with vanishing probability. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

def scaledSpectralCountEvent {W L : ℕ} (s : ℝ) (z : ℂ) (B : Set ℂ) (m : ℕ) :
    Set (BandMatrix W L) := {a | scaledBandWindowCount s z B a=m}

theorem measurableSet_scaledSpectralCountEvent {W L : ℕ} (s : ℝ) (z : ℂ) {B : Set ℂ}
    (hB : MeasurableSet B) (m : ℕ) : MeasurableSet (scaledSpectralCountEvent (W:=W) (L:=L) s z B m) :=
  measurableSet_eq_fun (measurable_scaledBandWindowCount s z hB) measurable_const

def poissonSpectralCountEvent (B : Set ℂ) (m : ℕ) : Set MarkedPoissonSample.State :=
  {x | MarkedPoissonSample.spectralWindowCount B x=m}

theorem measurableSet_poissonSpectralCountEvent {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    MeasurableSet (poissonSpectralCountEvent B m) :=
  measurableSet_eq_fun (MarkedPoissonSample.measurable_spectralWindowCount hB) measurable_const

set_option maxHeartbeats 1300000 in
theorem tendsto_real_countEvent_symmDiff_of_continuityWindows
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → MarkedPoissonSample.State} {π : (n : ℕ) → Ω → BandMatrix (W n) (L n)}
    (hτ : Measurable τ) (hπ : ∀ n, Measurable (π n))
    (hTarget : P.map τ = MarkedPoissonSample.law)
    (hMatrices : ∀ n, P.map (π n) = matrixLaw (W n) (L n))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (m : ℕ) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    (∀ {C : Set ℂ}, MeasurableSet C → Bornology.IsBounded C → volume (frontier C) = 0 →
      ∀ᵐ p ∂P, ∀ᶠ n in atTop, scaledBandWindowCount (s n) (z n) C (π n p) =
        MarkedPoissonSample.spectralWindowCount C (τ p)) →
    Tendsto (fun n ↦ P.real (((π n) ⁻¹' scaledSpectralCountEvent (s n) (z n) B m) ∆
      (τ ⁻¹' poissonSpectralCountEvent B m))) atTop (𝓝 0) := by
  intro s hContinuity
  let E (B : Set ℂ) n := π n ⁻¹' scaledSpectralCountEvent (s n) (z n) B m
  let D (B : Set ℂ) := τ ⁻¹' poissonSpectralCountEvent B m
  have hE {B : Set ℂ} (hB : MeasurableSet B) n : MeasurableSet (E B n) :=
    hπ n (measurableSet_scaledSpectralCountEvent (s n) (z n) hB m)
  have hD {B : Set ℂ} (hB : MeasurableSet B) : MeasurableSet (D B) :=
    hτ (measurableSet_poissonSpectralCountEvent hB m)
  have hMiddle {C : Set ℂ} (hC : MeasurableSet C) (hCb : Bornology.IsBounded C)
      (hFront : volume (frontier C)=0) :
      Tendsto (fun n ↦ P.real (E C n∆D C)) atTop (𝓝 0) := by
    have hAgree := hContinuity hC hCb hFront
    have hEvent : ∀ᵐ p ∂P,∀ᶠ n in atTop,(p∈E C n∆D C ↔ p∈(∅ : Set Ω)) := by
      filter_upwards [hAgree] with p hp
      filter_upwards [hp] with n hn
      have hEq : (p∈E C n ↔ p∈D C) := by
        change scaledBandWindowCount (s n) (z n) C (π n p)=m ↔
          MarkedPoissonSample.spectralWindowCount C (τ p)=m
        rw [hn]
      simp [Set.mem_symmDiff,hEq]
    have h := tendsto_setIntegral_of_ae_eventually_mem_iff P (fun _ ↦ measurable_const (a:=(1:ℝ)))
      (fun n ↦ (hE hC n).symmDiff (hD hC)) MeasurableSet.empty zero_le_one
        (fun _ _ ↦ by simp) (hEvent.mono fun p hp ↦ ⟨tendsto_const_nhds,hp⟩)
    simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_empty] using h
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨C,hC,hFront,_,hArea⟩ := exists_compact_areaNullFrontier_symmDiff_lt hB
    (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne isOpen_ball hBR
    (ENNReal.ofReal_pos.mpr (by positivity : 0<η/6)).ne'
  let U := B∆C
  have hU : MeasurableSet U := hB.symmDiff hC.measurableSet
  have hUb : Bornology.IsBounded U := (hBb.union hC.isBounded).subset symmDiff_subset_union
  have hAreaR : volume.real U<η/6 := by
    have he := (ENNReal.toReal_lt_toReal (FinitePlanarPoisson.boundedWindow_volume_lt_top hUb).ne
      ENNReal.ofReal_ne_top).mpr hArea
    rwa [ENNReal.toReal_ofReal (by positivity : 0≤η/6)] at he
  have hSrc n : P.real (E B n∆E C n)≤∫ a,(scaledBandWindowCount (s n) (z n) U a:ℝ) ∂matrixLaw (W n) (L n) := by
    have hMeas := (measurableSet_scaledSpectralCountEvent (W:=W n) (L:=L n) (s n) (z n) hB m).symmDiff
      (measurableSet_scaledSpectralCountEvent (s n) (z n) hC.measurableSet m)
    change (P (π n ⁻¹' (scaledSpectralCountEvent (s n) (z n) B m∆
      scaledSpectralCountEvent (s n) (z n) C m))).toReal≤_
    rw [← Measure.map_apply (hπ n) hMeas,hMatrices n]
    exact abs_scaledBandWindowCountEvent_variation_le_mean _ _ _ hB hC.measurableSet m
  have hTar : P.real (D C∆D B)≤volume.real U := by
    have hMeas := (measurableSet_poissonSpectralCountEvent hB m).symmDiff
      (measurableSet_poissonSpectralCountEvent hC.measurableSet m)
    rw [symmDiff_comm]
    change (P (τ ⁻¹' (poissonSpectralCountEvent B m∆poissonSpectralCountEvent C m))).toReal≤_
    rw [← Measure.map_apply hτ hMeas,hTarget]
    exact MarkedPoissonSample.real_spectralWindowCountEvent_variation_le_area hB hC.measurableSet hBb hC.isBounded m
  have hSrcMean := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit hMean
    hδ hδ' W L hW hL hN hScale z hz hU hUb
  have hSrcSmall := hSrcMean.eventually
    (gt_mem_nhds (hAreaR.trans (by linarith : η/6<η/3)))
  have hMidSmall := (hMiddle hC.measurableSet hC.isBounded hFront).eventually (gt_mem_nhds (by positivity : 0<η/3))
  filter_upwards [hSrcSmall,hMidSmall] with n hn hMid
  change dist (P.real (E B n∆D B)) 0<η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have hTriangle₁ := measureReal_symmDiff_le (μ:=P) (s:=E B n) (t:=E C n) (D B)
  have hTriangle₂ := measureReal_symmDiff_le (μ:=P) (s:=E C n) (t:=D C) (D B)
  have hSource := (hSrc n).trans_lt hn
  linarith only [hTriangle₁,hTriangle₂,hSource,hMid,hTar,hAreaR,hη]

theorem tendsto_real_countEvent_symmDiff_in_markedCoupling
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    (P : Measure (WholeLocationCouplingSpace W L)) [IsProbabilityMeasure P]
    (hTarget : P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law)
    (hMatrices : ∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (m : ℕ) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    (∀ᵐ p ∂P,Tendsto (fun n ↦ wholePeriodicBarycenterObservation (s n) (z n) (p.2 n)) atTop
      (𝓝 (MarkedPoissonSample.configuration p.1.1))) →
    Tendsto (fun n ↦ P.real (((fun p ↦ p.2 n) ⁻¹' scaledSpectralCountEvent (s n) (z n) B m)∆
      ((fun p ↦ p.1.1) ⁻¹' poissonSpectralCountEvent B m))) atTop (𝓝 0) := by
  intro s hVague
  exact tendsto_real_countEvent_symmDiff_of_continuityWindows hMean hδ hδ' W L hW hL hN hScale z hz P
    (measurable_fst.comp measurable_fst) (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
    hTarget hMatrices hB hBb m
    (fun hC hCb hFront ↦ ae_eventually_spectralCounts_agree_of_vague s z P hTarget hVague hC hCb hFront)

end NHBandPoisson
