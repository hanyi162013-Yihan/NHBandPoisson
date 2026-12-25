module

public import NHBandPoisson.RadialAreaPoissonProcess
public import NHBandPoisson.PoissonBorelWindowCountLimit
public import NHBandPoisson.PoissonBandwidthErrorBounds

/-! Total variation convergence of the radial count vector holds
uniformly at bulk centers for arbitrary bounded Borel time windows. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace NHBandPoisson

theorem radialAreaSpectralPointProcessLaw_counts {W L : ℕ} (μ : Measure (BandMatrix W L))
    [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) {I : Type*} (B : I → Set ℝ)
    (hB : ∀ i,MeasurableSet (B i)) :
    (radialAreaSpectralPointProcessLaw μ s z : Measure PlanarVagueMeasure).map (radialAreaObservationCounts B)=
      scaledBandWindowCountVectorLaw μ s z (fun i ↦ radialArea ⁻¹' (B i)) := by
  let F (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) :=
    radialAreaComplex ((s:ℂ)*(orderedEigenvalues A j-z))
  have hF : Measurable F := Measurable.of_eval fun j ↦
    isProperMap_radialAreaComplex.continuous.measurable.comp
      (((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul _)
  rw [radialAreaSpectralPointProcessLaw_toMeasure]
  change (μ.map (PlanarVagueMeasure.ofFinite ∘ F)).map (radialAreaObservationCounts B)=_
  rw [Measure.map_map (measurable_radialAreaObservationCounts B hB)
    (PlanarVagueMeasure.continuous_ofFinite.measurable.comp hF)]
  unfold scaledBandWindowCountVectorLaw
  congr 1
  funext A i
  change ⌊((PlanarVagueMeasure.ofFinite (F A)).measure (Complex.re ⁻¹' (B i))).toReal⌋₊=_
  rw [measure_ofFinite_eq_windowCount (F A) (Complex.continuous_re.measurable (hB i)),
    ENNReal.toReal_natCast,Nat.floor_natCast]
  rfl

def BulkRadialAreaCountVariation
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (m : ℕ) (B : Fin m → Set ℝ),(∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
      TendstoUniformlyOn (fun n (p : ℂ × Set (Fin m → ℕ)) ↦
        ((radialAreaSpectralPointProcessLaw (μ (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 : Measure PlanarVagueMeasure).map
          (radialAreaObservationCounts B)).real p.2)
        (fun p ↦ ((unitRadialAreaPoissonLaw : Measure PlanarVagueMeasure).map
          (radialAreaObservationCounts B)).real p.2) atTop (bulk δ×ˢuniv)

theorem bulkRadialAreaCountVariation_of_planar
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)] {ν : ℕ → ℂ → ℝ}
    (h : BulkPoissonBorelWindowCountVariationLimit μ ν) : BulkRadialAreaCountVariation μ ν := by
  intro δ hδ hδ' W L hW hL hN hScale m B hB hBb
  simpa only [radialAreaSpectralPointProcessLaw_counts _ _ _ B hB,unitRadialAreaPoissonLaw_counts B hB] using
    h δ hδ hδ' W L hW hL hN hScale m (fun i ↦ radialArea ⁻¹' (B i))
      (fun i ↦ continuous_radialArea.measurable (hB i)) (fun i ↦ isBounded_radialArea_preimage (hBb i))

def BulkRadialAreaPointProcessLimit
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ radialAreaSpectralPointProcessLaw (μ (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 unitRadialAreaPoissonLaw)

end NHBandPoisson
