module

public import NHBandPoisson.PoissonIIDFiniteObservation
public import NHBandPoisson.FiniteObservationSingleAtom
public import NHBandPoisson.BernoulliPoissonCountVariation
public import NHBandPoisson.PoissonRateVariation

/-! Attaching the same independent marks and taking a finite
observation preserves the count-law variation bounds. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

open FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T1Space X] [SecondCountableTopology X]

def bernoulliIIDObservationMeasure (p : Set.Icc (0:ℝ) 1) (ν : Measure X) [IsProbabilityMeasure ν] :
    Measure (FiniteBorelObservation X) :=
  ((bernoulliMeasure (1:ℕ) 0 p).prod (Measure.infinitePi (fun _ : ℕ ↦ ν))).map iidFiniteObservation

theorem bernoulliIIDObservationMeasure_eq (p : Set.Icc (0:ℝ) 1) (ν : Measure X) [IsProbabilityMeasure ν] :
    bernoulliIIDObservationMeasure p ν =
      ENNReal.ofReal (p:ℝ) • ν.map singleAtom +
      ENNReal.ofReal (1-(p:ℝ)) • Measure.dirac (⟨0⟩ : FiniteBorelObservation X) := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hF : Measurable (iidFiniteObservation (X := X)) := continuous_iidFiniteObservation.measurable
  have hPair (n : ℕ) : Measurable (Prod.mk n : (ℕ→X) → PoissonIIDSample X) := measurable_const.prodMk measurable_id
  have h0 : ((Measure.dirac (0:ℕ)).prod μ).map iidFiniteObservation =
      Measure.dirac (⟨0⟩ : FiniteBorelObservation X) := by
    rw [Measure.dirac_prod,Measure.map_map hF (hPair 0)]
    have hEq : iidFiniteObservation ∘ (Prod.mk 0 : (ℕ→X) → PoissonIIDSample X) =
        (fun _ ↦ (⟨0⟩ : FiniteBorelObservation X)) := by
      funext x
      apply isEmbedding_finiteMeasure.injective
      apply FiniteMeasure.toMeasure_injective
      change ∑ i ∈ Finset.range 0, Measure.dirac (x i) = 0
      simp
    rw [hEq,Measure.map_const,measure_univ,one_smul]
  have h1 : ((Measure.dirac (1:ℕ)).prod μ).map iidFiniteObservation = ν.map singleAtom := by
    rw [Measure.dirac_prod,Measure.map_map hF (hPair 1)]
    have hEq : iidFiniteObservation ∘ (Prod.mk 1 : (ℕ→X) → PoissonIIDSample X) =
        singleAtom ∘ fun x ↦ x 0 := by
      funext x
      change ofAtoms (Finset.range 1) x = singleAtom (x 0)
      rw [Finset.range_one,ofAtoms_singleton_eq_singleAtom]
    have hSingle : Measurable (singleAtom (X := X)) := continuous_singleAtom.measurable
    have hSelect : Measurable (fun x : ℕ → X ↦ x 0) := measurable_pi_apply 0
    rw [hEq,← Measure.map_map (μ := μ) hSingle hSelect]
    unfold μ
    rw [Measure.infinitePi_map_eval]
  change ((bernoulliMeasure (1:ℕ) 0 p).prod μ).map iidFiniteObservation = _
  rw [bernoulliMeasure_def,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_add _ _ hF,Measure.map_smul _ hF.aemeasurable,Measure.map_smul _ hF.aemeasurable,h0,h1]
  change (↑(unitInterval.toNNReal p):ℝ≥0∞) • ν.map singleAtom +
    (↑(unitInterval.toNNReal (unitInterval.symm p)):ℝ≥0∞) • Measure.dirac (⟨0⟩ : FiniteBorelObservation X) = _
  simp only [← ENNReal.ofReal_coe_nnreal,unitInterval.coe_toNNReal,unitInterval.coe_symm_eq]

theorem abs_bernoulliIIDObservationMeasure_sub_poisson_le (p : Set.Icc (0:ℝ) 1)
    (ν : Measure X) [IsProbabilityMeasure ν]
    {S : Set (FiniteBorelObservation X)} (hS : MeasurableSet S) :
    |(bernoulliIIDObservationMeasure p ν).real S-
      (poissonIIDObservationProbability (unitInterval.toNNReal p) ν : Measure _).real S| ≤ (p:ℝ)^2 := by
  have hF : Measurable (iidFiniteObservation (X := X)) := continuous_iidFiniteObservation.measurable
  change |(((bernoulliMeasure (1:ℕ) 0 p).prod (Measure.infinitePi (fun _ : ℕ ↦ ν))).map iidFiniteObservation).real S-
    (((poissonMeasure (unitInterval.toNNReal p)).prod (Measure.infinitePi (fun _ : ℕ ↦ ν))).map iidFiniteObservation).real S| ≤ _
  rw [map_measureReal_apply hF hS,map_measureReal_apply hF hS]
  exact abs_prod_measureReal_sub_le_of_same_snd _ _ _
    (fun T _ ↦ abs_bernoulliMeasure_sub_poissonMeasure_real_le p T) (hF hS)

theorem abs_poissonIIDObservationProbability_sub_le_rate_difference (a b : ℝ≥0)
    (ν : Measure X) [IsProbabilityMeasure ν]
    {S : Set (FiniteBorelObservation X)} (hS : MeasurableSet S) :
    |(poissonIIDObservationProbability a ν : Measure _).real S-
      (poissonIIDObservationProbability b ν : Measure _).real S| ≤ |(a:ℝ)-(b:ℝ)| := by
  have hF : Measurable (iidFiniteObservation (X := X)) := continuous_iidFiniteObservation.measurable
  change |(((poissonMeasure a).prod (Measure.infinitePi (fun _ : ℕ ↦ ν))).map iidFiniteObservation).real S-
    (((poissonMeasure b).prod (Measure.infinitePi (fun _ : ℕ ↦ ν))).map iidFiniteObservation).real S| ≤ _
  rw [map_measureReal_apply hF hS,map_measureReal_apply hF hS]
  exact abs_prod_measureReal_sub_le_of_same_snd _ _ _
    (fun T _ ↦ abs_poissonMeasure_real_sub_le_rate_difference a b T) (hF hS)

end NHBandPoisson
