module

public import NHBandPoisson.PhysicalLeafWholeSpectrumCounts
public import NHBandPoisson.IndependentProportionalPartitionEmpirical

/-! With independent matrices at successive sizes, the empirical
marked spectra and their bounded-window count laws converge almost surely. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology

namespace NHBandPoisson

universe u

def BulkIndependentPhysicalLeafEmpirical : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ p : I→Ioi (0:ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let ε n := poissonLocalizationTolerance (W n) (W n*L n)
          let F n := physicalLeafWholeSpectrumObservation (W:=W n) (P n) (e n) (s n) (z n) (ε n)
          let Q := (proportionalRingOpenPartitionPoissonLaw p).map appendLeafCopies
          (∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
            Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ F k (A k)) n) atTop (𝓝 Q)) ∧
          (∀ m : ℕ,∀ B : Fin m→Set ℂ,(∀ j,MeasurableSet (B j)) → (∀ j,Bornology.IsBounded (B j)) →
            ∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
              TendstoUniformly (fun n S ↦
                (empiricalObservationLaw (fun k ↦ familyWindowCountVector B (F k (A k))) n :
                  Measure (PhysicalLeafView I→Fin m→ℕ)).real S)
                (fun S ↦ ((Q:Measure (PhysicalLeafView I→PlanarVagueMeasure)).map
                  (familyWindowCountVector B)).real S) atTop)

set_option maxHeartbeats 1100000 in
theorem bulkIndependentPhysicalLeafEmpirical_of_spectral_and_count_limits
    (hLaw : BulkPeriodicPhysicalLeafWholeSpectrumLaw.{u})
    (hCounts : BulkPeriodicPhysicalLeafBorelCountLimit.{u}) :
    BulkIndependentPhysicalLeafEmpirical.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz s ε F Q
  have hF n : Measurable (F n) :=
    measurable_physicalLeafWholeSpectrumObservation (P n) (e n) (s n) (z n) (ε n)
  have hCopy : Continuous (appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)) := continuous_appendLeafCopies
  refine ⟨?_,?_⟩
  · apply ae_tendsto_empirical_of_independentBandMatrixLaw matrixLaw W L F hF
    · exact hLaw δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz
    · exact innerRegular_probabilityMeasure_map_continuous _ hCopy
        (innerRegular_probabilityMeasure_map_continuous _
          (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum)
          (independentProportionalPlanarPoissonLaw_innerRegular p))
  · intro m B hB hBb
    let G n := familyWindowCountVector B ∘ F n
    let Z₀ := proportionalPartitionPoissonSample p
    let Z := appendLeafCopies ∘ Z₀
    let ν := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
    have hR := measurable_familyWindowCountVector (K:=PhysicalLeafView I) B hB
    have hG n : Measurable (G n) := hR.comp (hF n)
    let T := (Q:Measure (PhysicalLeafView I→PlanarVagueMeasure)).map (familyWindowCountVector B)
    let : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
    apply ae_tendstoUniformly_empirical_of_independentBandMatrixLaw matrixLaw W L G hG T
    intro x
    have hZ₀ : Measurable Z₀ := measurable_proportionalPartitionPoissonSample p
    have hZ : Measurable Z := hCopy.measurable.comp hZ₀
    have hT : ν.map (familyWindowCountVector B ∘ Z)=T := by
      rw [← Measure.map_map hR hZ]
      unfold Z
      rw [← Measure.map_map hCopy.measurable hZ₀,map_proportionalPartitionPoissonSample]
      rfl
    have hTV := tendstoUniformly_physicalLeafWholeSpectrumWindowCounts hCounts hδ hδ' W L
      hW hL hN hScale P e hLeaf p hp z hz m B hB hBb
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [Metric.tendstoUniformly_iff.mp hTV a ha] with n hn
    have he := hn {x}
    change dist ((ν.map (familyWindowCountVector B ∘ Z)).real {x})
      (((matrixLaw (W n) (L n)).map (G n)).real {x})<a at he
    rwa [hT,dist_comm] at he

end NHBandPoisson
