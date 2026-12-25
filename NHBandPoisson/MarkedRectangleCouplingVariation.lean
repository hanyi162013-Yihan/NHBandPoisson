module

public import NHBandPoisson.MarkedRectangleCountStability
public import NHBandPoisson.PhysicalLocationWholeBorelCoupling

/-! In a full-plane marked coupling, the exact count in a Borel
spectral rectangle agrees with its target count in probability. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal symmDiff

namespace NHBandPoisson

theorem ae_eventually_markedRectangleCounts_agree_of_vague
    {W L : ℕ→ℕ} (maximizer b : Bool) (s : ℕ→ℝ) (z : ℕ→ℂ)
    (P : Measure (WholeLocationCouplingSpace W L))
    (hTarget : P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law)
    (hVague : ∀ᵐ p ∂P,Tendsto (fun n ↦ periodicLocationObservation maximizer (s n) (z n) (p.2 n))
      atTop (𝓝 (MarkedPoissonSample.configuration p.1.1)))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hFrontier : volume (frontier B)=0)
    {T : Set ℝ} (hT : MeasurableSet T) (hTb : Bornology.IsBounded T)
    (hLocation : uniformBlockLocationLaw (frontier T)=0) :
    ∀ᵐ p ∂P,∀ᶠ n in atTop,
      markedVagueCount (orientedSpectralWindow b B T) (periodicLocationObservation maximizer (s n) (z n) (p.2 n))=
        markedVagueCount (orientedSpectralWindow b B T) (MarkedPoissonSample.configuration p.1.1) := by
  let D := orientedSpectralWindow b B T
  have hD : MeasurableSet D := measurableSet_orientedSpectralWindow b hB hT
  have hProj : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hNull := MarkedPoissonSample.ae_frontier_markedRectangle_null b hFrontier hLocation
  have hZero := ae_of_ae_map hProj.aemeasurable (hTarget.symm ▸ hNull)
  filter_upwards [hVague,hZero] with p hp hε
  have hC : IsCompact (closure D) := isCompact_closure_orientedSpectralWindow b hBb hTb
  have h := (LocallyFiniteBorelObservation.continuousAt_windowMass hD hC hε).tendsto.comp hp
  change Tendsto (fun n ↦ (periodicLocationObservation maximizer (s n) (z n) (p.2 n)).measure.real D)
    atTop (𝓝 ((MarkedPoissonSample.configuration p.1.1).measure.real D)) at h
  have hR (n : ℕ) : (periodicLocationObservation maximizer (s n) (z n) (p.2 n)).measure.real D=
      (markedVagueCount D (periodicLocationObservation maximizer (s n) (z n) (p.2 n)):ℝ) :=
    real_periodicLocationObservation_eq_markedVagueCount _ _ _ _ hD
  simp_rw [hR,MarkedPoissonSample.real_configuration_eq_markedVagueCount p.1.1 hD hBb
    (fun _ h ↦ h.2.1)] at h
  exact eventually_eq_of_natCast_tendsto h

set_option maxHeartbeats 1500000 in
theorem tendsto_real_markedRectangleMismatch_in_markedCoupling
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    (P : Measure (WholeLocationCouplingSpace W L)) [IsProbabilityMeasure P]
    (hTarget : P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law)
    (hMatrices : ∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n))
    (maximizer b : Bool) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {T : Set ℝ} (hT : MeasurableSet T) (hTb : Bornology.IsBounded T)
    (hLocation : uniformBlockLocationLaw (frontier T)=0) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    (∀ᵐ p ∂P,Tendsto (fun n ↦ periodicLocationObservation maximizer (s n) (z n) (p.2 n)) atTop
      (𝓝 (MarkedPoissonSample.configuration p.1.1))) →
    Tendsto (fun n ↦ P.real {p |
      markedVagueCount (orientedSpectralWindow b B T) (periodicLocationObservation maximizer (s n) (z n) (p.2 n))≠
        markedVagueCount (orientedSpectralWindow b B T) (MarkedPoissonSample.configuration p.1.1)}) atTop (𝓝 0) := by
  intro s hVague
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let A (B : Set ℂ) n (a : BandMatrix (W n) (L n)) :=
    markedVagueCount (orientedSpectralWindow b B T) (periodicLocationObservation maximizer (s n) (z n) a)
  let Q (B : Set ℂ) (x : MarkedPoissonSample.State) :=
    markedVagueCount (orientedSpectralWindow b B T) (MarkedPoissonSample.configuration x)
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hA {B : Set ℂ} (hB : MeasurableSet B) n : Measurable (A B n) :=
    (measurable_markedVagueCount (measurableSet_orientedSpectralWindow b hB hT)).comp
      (measurable_periodicLocationObservation maximizer (s n) (z n))
  have hQ {B : Set ℂ} (hB : MeasurableSet B) : Measurable (Q B) :=
    (measurable_markedVagueCount (measurableSet_orientedSpectralWindow b hB hT)).comp
      MarkedPoissonSample.continuous_configuration.measurable
  let middle (C : Set ℂ) n := {p | A C n (π n p)≠Q C (τ p)}
  have hMid {C : Set ℂ} (hC : MeasurableSet C) (hCb : Bornology.IsBounded C)
      (hFrontier : volume (frontier C)=0) :
      Tendsto (fun n ↦ P.real (middle C n)) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P
    · intro n
      exact (measurableSet_eq_fun ((hA hC n).comp (hπ n)) ((hQ hC).comp hτ)).compl
    exact (ae_eventually_markedRectangleCounts_agree_of_vague maximizer b s z P hTarget hVague
      hC hCb hFrontier hT hTb hLocation).mono (fun _ hp ↦ hp.mono (fun _ hn ↦ not_not.mpr hn))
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
  let source n := {p | A B n (π n p)≠A C n (π n p)}
  let target := {p | Q C (τ p)≠Q B (τ p)}
  have hSrc n : P.real (source n)≤∫ a,(scaledBandWindowCount (s n) (z n) U a:ℝ) ∂matrixLaw (W n) (L n) := by
    have hMeas : MeasurableSet {a | A B n a≠A C n a} :=
      (measurableSet_eq_fun (hA hB n) (hA hC.measurableSet n)).compl
    change (P (π n ⁻¹' {a | A B n a≠A C n a})).toReal≤_
    rw [← Measure.map_apply (hπ n) hMeas,hMatrices n]
    exact real_markedRectangle_mismatch_le_mean _ maximizer b (s n) (z n) hB hC.measurableSet T
  have hTar : P.real target≤volume.real U := by
    have hMeas : MeasurableSet {x | Q B x≠Q C x} :=
      (measurableSet_eq_fun (hQ hB) (hQ hC.measurableSet)).compl
    have ht : target=τ ⁻¹' {x | Q B x≠Q C x} := by ext p; exact (ne_comm)
    rw [ht,measureReal_def,← Measure.map_apply hτ hMeas,hTarget]
    exact MarkedPoissonSample.real_markedRectangle_mismatch_le_area b hB hC.measurableSet hBb hC.isBounded T
  have hSrcMean := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit hMean
    hδ hδ' W L hW hL hN hScale z hz hU hUb
  have hSrcSmall := hSrcMean.eventually
    (gt_mem_nhds (hAreaR.trans (by linarith : η/6<η/3)))
  have hMidSmall := (hMid hC.measurableSet hC.isBounded hFront).eventually (gt_mem_nhds (by positivity : 0<η/3))
  filter_upwards [hSrcSmall,hMidSmall] with n hn hm
  change dist (P.real (middle B n)) 0<η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have hSub : middle B n⊆source n∪(middle C n∪target) := by
    intro p hp
    apply not_not.mp
    intro h
    have h₁ : A B n (π n p)=A C n (π n p) := not_not.mp fun hNe ↦ h (Or.inl hNe)
    have h₂ : A C n (π n p)=Q C (τ p) := not_not.mp fun hNe ↦ h (Or.inr (Or.inl hNe))
    have h₃ : Q C (τ p)=Q B (τ p) := not_not.mp fun hNe ↦ h (Or.inr (Or.inr hNe))
    exact hp (h₁.trans (h₂.trans h₃))
  have hAll := measureReal_mono (μ:=P) hSub
  have hUnion := measureReal_union_le (μ:=P) (source n) (middle C n∪target)
  have hUnion' := measureReal_union_le (μ:=P) (middle C n) target
  have hLeft := (hSrc n).trans_lt hn
  linarith only [hAll,hUnion,hUnion',hLeft,hm,hTar,hAreaR,hη]

end NHBandPoisson
