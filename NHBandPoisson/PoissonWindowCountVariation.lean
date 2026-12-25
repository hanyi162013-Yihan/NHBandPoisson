module

public import NHBandPoisson.PlanarPoissonIndependentWindowCounts
public import NHBandPoisson.DiscreteProbabilityVariation

/-! The unfolded count vector converges in total variation to the
product Poisson law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem measurable_scaledBandWindowCount {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) : Measurable (scaledBandWindowCount (W:=W) (L:=L) s z B) := by
  classical
  let Y := B.indicator (1 : ℂ→ℕ)
  let x (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :=
    (s:ℂ)*(orderedEigenvalues A j-z)
  have hY : Measurable Y := measurable_const.indicator hB
  have hx (j : Fin (Fintype.card (Site W L))) : Measurable (x j) :=
    ((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul (s:ℂ)
  have he (A : BandMatrix W L) : scaledBandWindowCount s z B A=∑ j,Y (x j A) :=
    scaledBandWindowCount_eq_sum s z B A
  rw [show scaledBandWindowCount (W:=W) (L:=L) s z B=(fun A ↦ ∑ j,Y (x j A)) from funext he]
  exact Finset.measurable_fun_sum _ fun j _ ↦ hY.comp (hx j)

/-- Law of the actual vector of counts in finitely many unfolded windows. -/
noncomputable def scaledBandWindowCountVectorLaw {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) (B : I→Set ℂ) : Measure (I→ℕ) :=
  μ.map (fun A i ↦ scaledBandWindowCount s z (B i) A)

omit [Fintype I] in
theorem measurable_scaledBandWindowCountVector {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    Measurable (fun (A : BandMatrix W L) i ↦ scaledBandWindowCount s z (B i) A) :=
  measurable_pi_iff.mpr fun i ↦ measurable_scaledBandWindowCount s z (hB i)

omit [Fintype I] in
theorem isProbabilityMeasure_scaledBandWindowCountVectorLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    IsProbabilityMeasure (scaledBandWindowCountVectorLaw μ s z B) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaledBandWindowCountVector (W:=W) (L:=L) s z hB).aemeasurable).mpr inferInstance

theorem scaledBandWindowCountVectorLaw_singleton {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (k : I→ℕ) :
    scaledBandWindowCountVectorLaw μ s z B {k}=μ {A | ∀ i,scaledBandWindowCount s z (B i) A=k i} := by
  unfold scaledBandWindowCountVectorLaw
  rw [Measure.map_apply (measurable_scaledBandWindowCountVector s z hB) (measurableSet_singleton _)]
  congr 1
  ext A
  change (fun i ↦ scaledBandWindowCount s z (B i) A)∈({k}:Set (I→ℕ)) ↔ _
  exact mem_singleton_iff.trans funext_iff

/-- Independent Poisson variables with means equal to the window areas. -/
noncomputable def planarPoissonWindowCountVectorLaw (B : I→Set ℂ) : Measure (I→ℕ) :=
  Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal)

instance (B : I→Set ℂ) : IsProbabilityMeasure (planarPoissonWindowCountVectorLaw B) := by
  unfold planarPoissonWindowCountVectorLaw
  infer_instance

theorem planarPoissonWindowCountVectorLaw_singleton (B : I→Set ℂ) (k : I→ℕ) :
    planarPoissonWindowCountVectorLaw B {k}=∏ i,poissonMeasure (volume (B i)).toNNReal {k i} := by
  have he : ({k}:Set (I→ℕ))=univ.pi (fun i ↦ {k i}) := by
    ext n
    simp only [mem_singleton_iff,Set.mem_pi,mem_univ,true_implies]
    exact funext_iff
  rw [planarPoissonWindowCountVectorLaw,he,Measure.pi_pi]

theorem tendstoUniformly_scaledBandWindowCountVectorLaw
    {W L : ℕ→ℕ} (μ : ∀ n : ℕ,Measure (BandMatrix (W n) (L n)))
    [∀ n,IsProbabilityMeasure (μ n)] (s : ℕ→ℝ) (z : ℕ→ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw))
    {B : I→Set ℂ} (hB : ∀ i,IsCompact (B i)) (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) :
    TendstoUniformly (fun n S ↦ (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B).real S)
      (fun S ↦ (planarPoissonWindowCountVectorLaw B).real S) atTop := by
  let P (n : ℕ) := scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B
  let Q := planarPoissonWindowCountVectorLaw B
  have hMeas (i : I) : MeasurableSet (B i) := (hB i).measurableSet
  let : ∀ n,IsProbabilityMeasure (P n) := fun n ↦
    isProbabilityMeasure_scaledBandWindowCountVectorLaw (μ n) (s n) (z n) hMeas
  have hPQ (k : I→ℕ) : Tendsto (fun n ↦ P n {k}) atTop (𝓝 (Q {k})) := by
    have hLim := tendsto_scaledBandWindowCountProbabilities_independent μ s z h hB hNull hDis k
    simpa only [P,Q,scaledBandWindowCountVectorLaw_singleton _ _ _ hMeas,
      planarPoissonWindowCountVectorLaw_singleton] using hLim
  exact tendstoUniformly_discreteProbability_of_singletons P Q (fun k ↦
    (ENNReal.tendsto_toReal (measure_ne_top Q {k})).comp (hPQ k))

end NHBandPoisson
