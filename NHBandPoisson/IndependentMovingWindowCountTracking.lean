module

public import NHBandPoisson.NaturallyUnfoldedBorelCountVariation
public import NHBandPoisson.IndependentEmpiricalTracking
public import NHBandPoisson.IndependentBandEmpiricalPoisson
public import NHBandPoisson.PoissonCountVectorTightness

/-! Empirical count laws of independently sampled matrices track the
averaged Poisson count law even when the windows' overlaps vary. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ae_tendstoUniformly_empirical_of_independentBandMatrixLaw_sub_averageModel
    {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (W L : ℕ → ℕ) (F : ∀ n,BandMatrix (W n) (L n) → X) (hF : ∀ n,Measurable (F n))
    (Q : ℕ → Measure X) [∀ i,IsProbabilityMeasure (Q i)]
    (hQ : ∀ ε>0,∃ K : Finset X,∀ i,(Q i).real (K:Set X)ᶜ≤ε)
    (hClose : TendstoUniformly (fun n S ↦ ((μ (W n) (L n)).map (F n)).real S-(Q n).real S)
      (fun _ ↦ 0) atTop) :
    ∀ᵐ A ∂independentBandMatrixLaw μ W L,
      TendstoUniformly (fun n S ↦ (empiricalObservationLaw (fun k ↦ F k (A k)) n : Measure X).real S-
        (averageProbabilityLaw Q n : Measure X).real S) (fun _ ↦ 0) atTop := by
  let P := independentBandMatrixLaw μ W L
  let G (n : ℕ) (A : ∀ i,BandMatrix (W i) (L i)) := F n (A n)
  have hG n : Measurable (G n) := (hF n).comp (measurable_pi_apply n)
  have hMap n : P.map (G n)=(μ (W n) (L n)).map (F n) := by
    have hEval : P.map (fun A ↦ A n)=μ (W n) (L n) := Measure.infinitePi_map_eval _ n
    change P.map (F n ∘ (fun A ↦ A n))=_
    rw [← Measure.map_map (hF n) (measurable_pi_apply n),hEval]
  apply ae_tendstoUniformly_empiricalObservationLaw_sub_averageModel P G hG (iIndepFun_infinitePi hF) Q hQ
  simpa only [hMap] using hClose

universe u

def BulkNaturallyUnfoldedEmpiricalCountTracking (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ),
        ∀ (hB : ∀ i,MeasurableSet (B i)),(∀ i,Bornology.IsBounded (B i)) →
        ∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),(∀ n,0≤R n) → (∀ n i,‖a n i‖≤R n) →
          Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
          ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
            let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            let v (n : ℕ) (i : I) := z n+a n i/(s n:ℂ)
            let t (n : ℕ) (i : I) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n i))
            let Q (n : ℕ) := PlanarPoissonSample.borelWindowCountVectorLaw
              (fun i ↦ translatedWindow (a n i) (B i))
            have : ∀ n,IsProbabilityMeasure (Q n) := fun n ↦
              PlanarPoissonSample.isProbabilityMeasure_borelWindowCountVectorLaw
                (fun i ↦ measurableSet_translatedWindow (a n i) (hB i))
            ∀ᵐ A ∂independentBandMatrixLaw μ W L,
              TendstoUniformly (fun n S ↦
                (empiricalObservationLaw (fun k i ↦ scaledBandWindowCount (t k i) (v k i) (B i) (A k)) n :
                  Measure (I → ℕ)).real S - (averageProbabilityLaw Q n : Measure (I → ℕ)).real S)
                (fun _ ↦ 0) atTop

theorem bulkNaturallyUnfoldedEmpiricalCountTracking_of_variation
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hVar : BulkNaturallyUnfoldedBorelCountVariation.{u} μ) :
    BulkNaturallyUnfoldedEmpiricalCountTracking.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale I _ B hB hBb a R hR hBounds hGrowth z hz s v t Q hQ
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) i :=
    scaledBandWindowCount (t n i) (v n i) (B i) A
  have hF n : Measurable (F n) := Measurable.of_eval (fun i ↦
    measurable_scaledBandWindowCount (t n i) (v n i) (hB i))
  apply ae_tendstoUniformly_empirical_of_independentBandMatrixLaw_sub_averageModel μ W L F hF Q
    (PlanarPoissonSample.translatedBorelWindowCountVectorLaws_uniformlyTight hB hBb a)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hVar δ hδ hδ' W L hW hL hN hScale I B hB hBb a R hR hBounds hGrowth z hz (ε/2)
    (by positivity)] with n hn S
  rw [dist_comm,Real.dist_eq,sub_zero]
  exact (hn S).trans_lt (half_lt_self hε)

end NHBandPoisson
