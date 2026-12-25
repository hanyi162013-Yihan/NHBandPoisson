module

public import NHBandPoisson.ProportionalPartitionBorelCountLimit
public import NHBandPoisson.IndependentSpectralEmpiricalCounts

/-! For independent periodic matrices across sizes, the joint empirical
laws of the intact spectrum, its cut, and all labeled subpaths converge
almost surely. Fixed finite Borel window families give total variation
convergence of the corresponding empirical count laws. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped Topology

namespace NHBandPoisson

open PlanarVagueMeasure

universe u

def BulkIndependentProportionalPartitionEmpirical : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let F (n : ℕ) (A : BandMatrix (W n) (L n)) :=
            withParentSpectrum (openCutConfiguration (s n) (z n) A)
              (ringPartitionConfiguration (P n) (e n) (s n) (z n) A)
          (∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
            Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ F k (A k)) n) atTop
              (𝓝 (proportionalRingOpenPartitionPoissonLaw p))) ∧
          (∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ j,MeasurableSet (B j)) →
            (∀ j,Bornology.IsBounded (B j)) →
              ∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
                TendstoUniformly (fun n S ↦
                  (empiricalObservationLaw (fun k ↦ familyWindowCountVector B (F k (A k))) n :
                    Measure (Option (Option I) → Fin m → ℕ)).real S)
                  (fun S ↦ ((proportionalRingOpenPartitionPoissonLaw p :
                    Measure (Option (Option I) → PlanarVagueMeasure)).map
                    (familyWindowCountVector B)).real S) atTop)

theorem bulkIndependentProportionalPartitionEmpirical_of_spectral_and_count_limits
    (hLaw : BulkProportionalRingOpenPartitionLimit.{u})
    (hCountLaw : BulkProportionalRingOpenPartitionBorelCountLimit.{u}) :
    BulkIndependentProportionalPartitionEmpirical.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz s F
  have hF (n : ℕ) : Measurable (F n) := measurable_withParentSpectrum
    (measurable_openCutConfiguration (s n) (z n)) (measurable_ringPartitionConfiguration (P n) (e n) (s n) (z n))
  let Q := proportionalRingOpenPartitionPoissonLaw p
  refine ⟨?_,?_⟩
  · apply ae_tendsto_empirical_of_independentBandMatrixLaw matrixLaw W L F hF
    · exact hLaw δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz
    · exact innerRegular_probabilityMeasure_map_continuous _
        (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum)
        (independentProportionalPlanarPoissonLaw_innerRegular p)
  · intro m B hB hBb
    let G n := familyWindowCountVector B ∘ F n
    have hR := measurable_familyWindowCountVector (K:=Option (Option I)) B hB
    have hG n : Measurable (G n) := hR.comp (hF n)
    let T := (Q : Measure (Option (Option I) → PlanarVagueMeasure)).map (familyWindowCountVector B)
    let : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
    apply ae_tendstoUniformly_empirical_of_independentBandMatrixLaw matrixLaw W L G hG T
    intro x
    have hMap n : (matrixLaw (W n) (L n)).map (G n)=
        ((ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n) :
          Measure (Option (Option I) → PlanarVagueMeasure)).map (familyWindowCountVector B)) := by
      change (matrixLaw (W n) (L n)).map (familyWindowCountVector B ∘ F n)=_
      rw [← Measure.map_map hR (hF n)]
      rfl
    simp_rw [hMap]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := hCountLaw δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz m B hB hBb
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn
    rw [dist_comm]
    exact hn {x}

end NHBandPoisson
