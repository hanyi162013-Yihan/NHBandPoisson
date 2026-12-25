module

public import NHBandPoisson.IndependentEmpiricalDiscreteLimit
public import NHBandPoisson.IndependentBandEmpiricalPoisson

/-! With independent matrices at successive sizes, empirical count
probabilities converge simultaneously for all events in bounded Borel
windows. The count distribution converges in total variation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ae_tendstoUniformly_empirical_of_independentBandMatrixLaw
    {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (W L : ℕ → ℕ) (F : ∀ n,BandMatrix (W n) (L n) → X) (hF : ∀ n,Measurable (F n))
    (Q : Measure X) [IsProbabilityMeasure Q]
    (hQ : ∀ x,Tendsto (fun n ↦ ((μ (W n) (L n)).map (F n)).real {x}) atTop (𝓝 (Q.real {x}))) :
    ∀ᵐ A ∂independentBandMatrixLaw μ W L,
      TendstoUniformly (fun n S ↦ (empiricalObservationLaw (fun k ↦ F k (A k)) n : Measure X).real S)
        (fun S ↦ Q.real S) atTop := by
  let P := independentBandMatrixLaw μ W L
  let G (n : ℕ) (A : ∀ i,BandMatrix (W i) (L i)) := F n (A n)
  have hG n : Measurable (G n) := (hF n).comp (measurable_pi_apply n)
  have hMap n : P.map (G n)=(μ (W n) (L n)).map (F n) := by
    have hEval : P.map (fun A ↦ A n)=μ (W n) (L n) := Measure.infinitePi_map_eval _ n
    change P.map (F n ∘ (fun A ↦ A n))=_
    rw [← Measure.map_map (hF n) (measurable_pi_apply n),hEval]
  apply ae_tendstoUniformly_empiricalObservationLaw_discrete P G hG (iIndepFun_infinitePi hF) Q
  simp_rw [hMap]
  exact hQ

def BulkIndependentEmpiricalBorelWindowCounts
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ → ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ m : ℕ,∀ (B : Fin m → Set ℂ),(∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
      ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
        let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
        ∀ᵐ A ∂independentBandMatrixLaw μ W L,
          TendstoUniformly (fun n S ↦ (empiricalObservationLaw
            (fun k i ↦ scaledBandWindowCount (s k) (z k) (B i) (A k)) n : Measure (Fin m → ℕ)).real S)
            (fun S ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real S) atTop

theorem bulkIndependentEmpiricalBorelWindowCounts_of_variation
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)] {ν : ℕ → ℂ → ℝ}
    (hVar : BulkPoissonBorelWindowCountVariationLimit μ ν) :
    BulkIndependentEmpiricalBorelWindowCounts μ ν := by
  intro δ hδ hδ' W L hW hL hN hScale m B hB hBb z hz s
  let Q := PlanarPoissonSample.borelWindowCountVectorLaw B
  let : IsProbabilityMeasure Q := PlanarPoissonSample.isProbabilityMeasure_borelWindowCountVectorLaw hB
  apply ae_tendstoUniformly_empirical_of_independentBandMatrixLaw μ W L _ (fun n ↦
    measurable_scaledBandWindowCountVector (s n) (z n) hB) Q
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := hVar δ hδ hδ' W L hW hL hN hScale m B hB hBb
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
  rw [dist_comm]
  exact hn (z n,{k}) ⟨hz n,mem_univ _⟩

universe u

def BulkSeparatedIndependentEmpiricalCounts (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ → ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ) (K : ℝ),
      (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) K) →
      ∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),(∀ n,0<R n) →
        (∀ n i,K+‖a n i‖≤R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0) →
        (∀ᶠ n in atTop,∀ i j,i≠j →
          volume (translatedWindow (a n i) (B i)∩translatedWindow (a n j) (B j))=0) →
        ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
          let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          ∀ᵐ A ∂independentBandMatrixLaw μ W L,
            TendstoUniformly (fun n S ↦
              (empiricalObservationLaw (fun k i ↦
                scaledBandWindowCount (s k) (z k) (translatedWindow (a k i) (B i)) (A k)) n :
                Measure (I → ℕ)).real S) (fun S ↦ (planarPoissonWindowCountVectorLaw B).real S) atTop

theorem bulkSeparatedIndependentEmpiricalCounts_of_variation
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hVar : BulkTranslatedBorelWindowCountVariation.{u} μ) :
    BulkSeparatedIndependentEmpiricalCounts.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale I _ B K hB hBK a R hR hA hGrowth hDis z hz s
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) i :=
    scaledBandWindowCount (s n) (z n) (translatedWindow (a n i) (B i)) A
  have hF n : Measurable (F n) := measurable_scaledBandWindowCountVector (s n) (z n) (fun i ↦
    measurableSet_translatedWindow (a n i) (hB i))
  apply ae_tendstoUniformly_empirical_of_independentBandMatrixLaw μ W L F hF (planarPoissonWindowCountVectorLaw B)
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := eventually_productPoissonTranslatedWindowCountApproximation hVar hδ hδ' W L hW hL hN hScale
    hB hBK a R hR hA hGrowth hDis (show 0<ε/2 by positivity)
  filter_upwards [h] with n hn
  rw [Real.dist_eq]
  exact (hn (z n) (hz n) {k}).trans_lt (half_lt_self hε)

end NHBandPoisson
