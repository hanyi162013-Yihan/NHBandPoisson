module

public import NHBandPoisson.ProductWeakConvergence
public import NHBandPoisson.SeparatedNaturalUnfoldingLimit

/-! Countably many moving centers converge jointly in the product
of vague topologies when each fixed pair separates in unfolded coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def countableUnitPlanarPoissonLaw (I : Type*) : ProbabilityMeasure (I → PlanarVagueMeasure) :=
  ⟨Measure.infinitePi (fun _ : I ↦ (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)),inferInstance⟩

theorem countableUnitPlanarPoissonLaw_innerRegular (I : Type*) [Countable I] :
    (countableUnitPlanarPoissonLaw I : Measure (I → PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen := by
  let : BorelSpace PlanarPoissonSample.State := by
    change BorelSpace ((m : ℕ) → PlanarPoissonWindow.State m)
    infer_instance
  let : BorelSpace (I → PlanarPoissonSample.State) := Pi.borelSpace
  let P := Measure.infinitePi (fun _ : I ↦ PlanarPoissonSample.law)
  let G (x : I → PlanarPoissonSample.State) (i : I) := PlanarPoissonSample.configuration (x i)
  have hG : Continuous G := continuous_pi fun i ↦ PlanarPoissonSample.continuous_configuration.comp (continuous_apply i)
  have hLaw : P.map G = (countableUnitPlanarPoissonLaw I : Measure (I → PlanarVagueMeasure)) := by
    unfold P G countableUnitPlanarPoissonLaw
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ PlanarPoissonSample.continuous_configuration.measurable)]
    rfl
  rw [← hLaw]
  intro U hU r hr
  rw [Measure.map_apply hG.measurable hU.measurableSet] at hr
  obtain ⟨S,hSU,hS,hrS⟩ := innerRegular_isCompact_isClosed_measurableSet_of_finite P
    (hU.preimage hG).measurableSet r hr
  have hK : IsCompact (G '' S) := hS.1.image hG
  refine ⟨G '' S,Set.image_subset_iff.mpr hSU,hK,?_⟩
  rw [Measure.map_apply hG.measurable hK.isClosed.measurableSet]
  exact hrS.trans_le (measure_mono (Set.subset_preimage_image _ _))

theorem map_restrict_countableUnitPlanarPoissonLaw {I : Type*} (S : Finset I) :
    (countableUnitPlanarPoissonLaw I).map S.restrict = jointUnitPlanarPoissonLaw (I:=S) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.infinitePi_map_restrict (fun _ : I ↦ (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)) (I:=S)

theorem map_restrict_jointScaledBandSpectralPointProcessLaw
    {W L : ℕ} {I : Type*} (S : Finset I) (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : I → ℝ) (z : I → ℂ) :
    (jointScaledBandSpectralPointProcessLaw μ s z).map S.restrict =
      jointScaledBandSpectralPointProcessLaw μ (S.restrict s) (S.restrict z) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (jointScaledBandConfiguration s z)).map S.restrict =
    μ.map (jointScaledBandConfiguration (S.restrict s) (S.restrict z))
  have hS : Measurable (S.restrict (π:=fun _ : I ↦ PlanarVagueMeasure)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  rw [Measure.map_map hS (measurable_jointScaledBandConfiguration s z)]
  rfl

universe u

def BulkCountableSeparatedFullSpectrumLimit (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    [∀ W L,IsProbabilityMeasure (μ W L)] : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Countable I],∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),
        (∀ n,0≤R n) → (∀ n i,‖a n i‖≤R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
        (∀ i j,i≠j → Tendsto (fun n ↦ dist (a n i) (a n j)) atTop atTop) →
        ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
          let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let v (n : ℕ) (i : I) := z n+a n i/(s n:ℂ)
          Tendsto (fun n ↦ jointScaledBandSpectralPointProcessLaw (μ (W n) (L n))
            (fun _ ↦ s n) (v n)) atTop (𝓝 (countableUnitPlanarPoissonLaw I)) ∧
          Tendsto (fun n ↦ jointScaledBandSpectralPointProcessLaw (μ (W n) (L n))
            (fun i ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n i))) (v n))
            atTop (𝓝 (countableUnitPlanarPoissonLaw I))

theorem bulkCountableSeparatedFullSpectrumLimit_of_finite
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hFinite : BulkSeparatedFullSpectrumLimit.{u} μ) :
    BulkCountableSeparatedFullSpectrumLimit.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale I _ a R hR hBounds hGrowth hSep z hz s v
  let P n := jointScaledBandSpectralPointProcessLaw (μ (W n) (L n)) (fun _ : I ↦ s n) (v n)
  let Q n := jointScaledBandSpectralPointProcessLaw (μ (W n) (L n))
    (fun i ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n i))) (v n)
  let limitLaw := countableUnitPlanarPoissonLaw I
  have hProjected (S : Finset I) :
      Tendsto (fun n ↦ (P n).map S.restrict) atTop (𝓝 (limitLaw.map S.restrict)) ∧
        Tendsto (fun n ↦ (Q n).map S.restrict) atTop (𝓝 (limitLaw.map S.restrict)) := by
    classical
    have h := hFinite δ hδ hδ' W L hW hL hN hScale S (fun n ↦ S.restrict (a n)) R hR
      (fun n i ↦ hBounds n i.val) hGrowth
      (fun i j hn ↦ hSep i.val j.val (fun h' ↦ hn (Subtype.ext h'))) z hz
    change Tendsto (fun n ↦ (jointScaledBandSpectralPointProcessLaw _ _ _).map S.restrict) _ _
      ∧ Tendsto (fun n ↦ (jointScaledBandSpectralPointProcessLaw _ _ _).map S.restrict) _ _
    simp_rw [map_restrict_jointScaledBandSpectralPointProcessLaw,limitLaw,map_restrict_countableUnitPlanarPoissonLaw]
    exact h
  exact ⟨tendsto_of_finsetRestriction_tendsto (countableUnitPlanarPoissonLaw_innerRegular I) (fun S ↦ (hProjected S).1),
    tendsto_of_finsetRestriction_tendsto (countableUnitPlanarPoissonLaw_innerRegular I) (fun S ↦ (hProjected S).2)⟩

end NHBandPoisson
