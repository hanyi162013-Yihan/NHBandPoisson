module

public import NHBandPoisson.RingOpenTraceCenteredFullSequence
public import NHBandPoisson.PoissonUniformWindowCountVariation
public import NHBandPoisson.PhysicalLeafWindowCountIndicator

/-! For compact continuity windows, the two centered views of the
same matrix have the same count vector with probability tending to one. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def centeredCutWindowCountVector {W L : ℕ} {I : Type*} (s : ℝ) (z : ℂ) (B : I → Set ℂ)
    (A : BandMatrix W L) (b : Bool) : I → ℕ :=
  fun i ↦ scaledBandWindowCount s z (B i) (cutPairView (traceCenteredMatrix A) b)

theorem measurable_centeredCutWindowCountVector {W L : ℕ} {I : Type*}
    (s : ℝ) (z : ℂ) {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (b : Bool) :
    Measurable (fun A : BandMatrix W L ↦ centeredCutWindowCountVector s z B A b) :=
  (measurable_scaledBandWindowCountVector s z hB).comp
    ((measurable_cutPairView W L b).comp (continuous_traceCenteredMatrix W L).measurable)

set_option maxHeartbeats 5700000 in
theorem tendsto_centeredCutWindowCountDisagreement_of_fullSequence
    (h : BulkRingOpenTraceCenteredFullSequenceLimit)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (z : ℕ → ℂ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {I : Type*} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i, IsCompact (B i)) (hNull : ∀ i, volume (frontier (B i)) = 0) :
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
      {A | centeredCutWindowCountVector (s n) (z n) B A false ≠ centeredCutWindowCountVector (s n) (z n) B A true})
        atTop (𝓝 0) := by
  intro s
  obtain ⟨P,hP,hMarg,_,_,hAS⟩ := h δ hδ hδ' W L z hW hL hz hN hScale
  let Y := ℂ × PlanarPoissonSample.State
  let Ω := (Y × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let U (p : Ω) := p.1.1.2
  let E (n : ℕ) (p : Ω) := p.2 n
  have hE (n : ℕ) : Measurable (E n) := (measurable_pi_apply n).comp measurable_snd
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hE 0).aemeasurable).mp ((hMarg 0).symm ▸ inferInstance)
  have hU : MeasurePreserving U P PlanarPoissonSample.law := by
    refine ⟨measurable_fst.fst.snd,?_⟩
    change P.map (Prod.snd ∘ fun p : Ω ↦ p.1.1) = _
    rw [← Measure.map_map measurable_snd measurable_fst.fst,hP,
      Measure.map_snd_prod,measure_univ,one_smul]
  have hFront : ∀ᵐ p ∂P, ∀ i, PlanarPoissonSample.atoms (U p) (frontier (B i)) = 0 :=
    hU.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i ↦
      PlanarPoissonSample.ae_atoms_null_of_volume_null isClosed_frontier.measurableSet (hNull i))
  let D (n : ℕ) := {A : BandMatrix (W n) (L n) |
    centeredCutWindowCountVector (s n) (z n) B A false ≠ centeredCutWindowCountVector (s n) (z n) B A true}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_eq_fun
      (measurable_centeredCutWindowCountVector (s n) (z n) (fun i ↦ (hB i).measurableSet) false)
      (measurable_centeredCutWindowCountVector (s n) (z n) (fun i ↦ (hB i).measurableSet) true)).compl
  have hEv : ∀ᵐ p ∂P, ∀ᶠ n in atTop, p ∉ E n ⁻¹' D n := by
    filter_upwards [hAS,hFront] with p hp hfp
    let Q := PlanarPoissonSample.configuration (U p)
    let X (n : ℕ) (b : Bool) := centeredCutWindowCountVector (s n) (z n) B (E n p) b
    have hCount (i : I) (b : Bool) : Tendsto (fun n ↦ (X n b i:ℝ)) atTop
        (𝓝 (Q.measure.real (B i))) := by
      have hZero : Q.measure (frontier (B i)) = 0 := hfp i
      have hCon := PlanarVagueMeasure.continuousAt_windowMass (hB i).measurableSet (hB i).closure hZero
      refine (hCon.tendsto.comp (hp.2 b)).congr fun n ↦ ?_
      change (scaledSpectralConfiguration (s n) (z n) (cutPairView (traceCenteredMatrix (E n p)) b)).measure.real
        (B i) = _
      rw [measureReal_def,scaledSpectralConfiguration,measure_ofFinite_eq_windowCount _ (hB i).measurableSet,
        ENNReal.toReal_natCast]
      rfl
    have hEach (i : I) : ∀ᶠ n in atTop, X n false i = X n true i := by
      have hDist := ((hCount i false).sub (hCount i true)).abs
      rw [sub_self,abs_zero] at hDist
      filter_upwards [hDist.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
      exact by_contradiction fun he ↦ (not_le_of_gt hn) (abs_natCast_sub_ge_one he)
    filter_upwards [eventually_all.mpr hEach] with n hn
    exact fun hh ↦ hh (funext hn)
  have hLim := tendsto_measureReal_zero_of_ae_eventually_notMem P (fun n ↦ (hE n) (hD n)) hEv
  refine hLim.congr fun n ↦ ?_
  change P.real (E n ⁻¹' D n) = (matrixLaw (W n) (L n)).real (D n)
  rw [← map_measureReal_apply (hE n) (hD n),hMarg n]

end NHBandPoisson

