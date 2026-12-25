module

public import NHBandPoisson.PeriodicSampledAnchorVagueLaw
public import NHBandPoisson.LocallyFiniteVagueProperMap
public import NHBandPoisson.MarkedSpectralCouplingCounts

/-! Dropping the centered profiles preserves vague convergence and
recovers the physical location count of each unfolded spectrum. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped Classical ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def sampledAnchorSpectralPoint (p : SampledAnchorProfilePoint) : OrientedBarycenterPoint :=
  (p.1, p.2.1)

theorem isProperMap_sampledAnchorSpectralPoint : IsProperMap sampledAnchorSpectralPoint :=
  isProperMap_id.prodMap isProperMap_fst_of_compactSpace

def sampledAnchorSpectralProjection : SampledAnchorProfileObservation → MarkedVagueSpectrum :=
  mapProper isProperMap_sampledAnchorSpectralPoint

theorem continuous_sampledAnchorSpectralProjection : Continuous sampledAnchorSpectralProjection :=
  continuous_mapProper isProperMap_sampledAnchorSpectralPoint

theorem sampledAnchorSpectralProjection_poisson (x : MarkedPoissonSample.State) :
    sampledAnchorSpectralProjection (MarkedPoissonSample.sampledAnchorProfileConfiguration x) =
      MarkedPoissonSample.configuration x := by
  apply ext_measure
  change ((MarkedPoissonSample.atoms x).map MarkedPoissonSample.sampledAnchorProfilePoint).map
    sampledAnchorSpectralPoint = MarkedPoissonSample.atoms x
  rw [Measure.map_map isProperMap_sampledAnchorSpectralPoint.continuous.measurable
    MarkedPoissonSample.isProperMap_sampledAnchorProfilePoint.continuous.measurable]
  exact Measure.map_id

variable {W L : ℕ}

local notation "Index" => Fin (Fintype.card (Site W L))

theorem real_sampledAnchorSpectralProjection_orientedSpectralWindow [NeZero L]
    (s : ℝ) (z : ℂ) (p : FullAnchorInput W L)
    {B : Set ℂ} (hB : MeasurableSet B) {T : Set ℝ} (hT : MeasurableSet T)
    (hIn : Icc (0 : ℝ) 1 ⊆ T) :
    (sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation s z p)).measure.real
      (orientedSpectralWindow false B T) = (scaledBandWindowCount s z B p.1 : ℝ) := by
  let x (b : Bool) (j : Index) := (fullSampledRankObservation b s z j p).1
  let w (j : Index) := (s : ℂ) * (orderedEigenvalues p.1 j - z)
  change (mapProper isProperMap_sampledAnchorSpectralPoint
    (finite (FiniteBorelObservation.ofAtoms (Finset.univ : Finset (Bool × Index))
      (fun i ↦ (i.1, fullSampledRankObservation i.1 s z i.2 p))))).measure.real
        (orientedSpectralWindow false B T) = _
  rw [mapProper_finite_ofAtoms]
  change (((FiniteBorelObservation.ofAtoms Finset.univ (fun i : Bool × Index ↦ (i.1, x i.1 i.2))).finiteMeasure :
    Measure OrientedBarycenterPoint) (orientedSpectralWindow false B T)).toReal = (finitePointWindowCount w B : ℝ)
  rw [FiniteBorelObservation.ofAtoms_apply_orientedSpectralWindow x false hB hT,
    ← ENNReal.toReal_natCast, ← measure_ofFinite_eq_windowCount w hB]
  change (∑ i : Index, Measure.dirac (x false i) (B ×ˢ T)).toReal =
    ((∑ i : Index, Measure.dirac (w i)) B).toReal
  rw [Measure.finsetSum_apply]
  congr 1
  let e := Equiv.ofBijective _ (bijective_periodicRadialRankLineIndex false s z p.1)
  rw [← e.sum_comp (fun i ↦ Measure.dirac (w i) B)]
  apply Finset.sum_congr rfl
  intro j _
  have hLocation : (x false j).2 ∈ T := hIn (blockCoordinate_mem_unitInterval (readFullRankAnchor false s z j p).2)
  have hSpectral : (x false j).1 = w (e j) :=
    congrArg Prod.fst (periodicNearestMarkedPoint_eq_radialRankLineIndex false s z j p.1)
  rw [Measure.dirac_apply' _ (hB.prod hT), Measure.dirac_apply' _ hB, ← hSpectral]
  by_cases hj : (x false j).1 ∈ B
  · rw [indicator_of_mem (show x false j ∈ B ×ˢ T from ⟨hj, hLocation⟩), indicator_of_mem hj]
    rfl
  · rw [indicator_of_notMem (show x false j ∉ B ×ˢ T from fun h ↦ hj h.1), indicator_of_notMem hj]

theorem ae_eventually_sampledAnchorSpectralCounts_agree
    {W L : ℕ → ℕ} [∀ n, NeZero (L n)] (s : ℕ → ℝ) (z : ℕ → ℂ)
    (P : Measure (FullAnchorCouplingSpace W L))
    (hTarget : P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law)
    (hVague : ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))
      atTop (𝓝 (MarkedPoissonSample.sampledAnchorProfileConfiguration p.1.1)))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hBoundary : volume (frontier B) = 0) :
    ∀ᵐ p ∂P, ∀ᶠ n in atTop, scaledBandWindowCount (s n) (z n) B (p.2 n).1 =
      MarkedPoissonSample.spectralWindowCount B p.1.1 := by
  let T := Ioo (-1 : ℝ) 2
  have hT : Icc (0 : ℝ) 1 ⊆ T := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hInt : Icc (0 : ℝ) 1 ⊆ interior T := by rwa [isOpen_Ioo.interior_eq]
  have hProj : Measurable (fun p : FullAnchorCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hNull := MarkedPoissonSample.ae_frontier_orientedSpectralWindow_null false hBoundary hInt
  have hZero := ae_of_ae_map hProj.aemeasurable (hTarget.symm ▸ hNull)
  have hCount := MarkedPoissonSample.ae_real_orientedSpectralWindow_eq_count false hB hBb measurableSet_Ioo hT
  have hRead := ae_of_ae_map hProj.aemeasurable (hTarget.symm ▸ hCount)
  filter_upwards [hVague, hZero, hRead] with p hp hP hC
  have hv := continuous_sampledAnchorSpectralProjection.continuousAt.tendsto.comp hp
  rw [sampledAnchorSpectralProjection_poisson] at hv
  have hComp : IsCompact (closure (orientedSpectralWindow false B T)) :=
    isCompact_closure_orientedSpectralWindow false hBb (Metric.isBounded_Ioo (-1 : ℝ) 2)
  have h := (LocallyFiniteBorelObservation.continuousAt_windowMass
    (measurableSet_orientedSpectralWindow false hB measurableSet_Ioo) hComp hP).tendsto.comp hv
  change Tendsto (fun n ↦ (sampledAnchorSpectralProjection
      (periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))).measure.real (orientedSpectralWindow false B T))
    atTop (𝓝 ((MarkedPoissonSample.configuration p.1.1).measure.real (orientedSpectralWindow false B T))) at h
  change (MarkedPoissonSample.configuration p.1.1).measure.real (orientedSpectralWindow false B T) =
    (MarkedPoissonSample.spectralWindowCount B p.1.1 : ℝ) at hC
  have hR (n : ℕ) : (sampledAnchorSpectralProjection
      (periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))).measure.real
        (orientedSpectralWindow false B T) = (scaledBandWindowCount (s n) (z n) B (p.2 n).1 : ℝ) :=
    real_sampledAnchorSpectralProjection_orientedSpectralWindow _ _ _ hB measurableSet_Ioo hT
  simp_rw [hR, hC] at h
  exact eventually_eq_of_natCast_tendsto h

end NHBandPoisson
