module

public import NHBandPoisson.CrossoverPoissonLocatedKernel
public import NHBandPoisson.IndependentCountVectorPoissonError

/-! Condition an arc count vector on the event that it has one point
in the observation cells. The zero-probability case uses the empty vector. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def crossoverSingletonProbability (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ]
    (x : Ω) : unitInterval :=
  ⟨(μ x).real (range unitCountVector),measureReal_nonneg,measureReal_le_one⟩

theorem measurable_crossoverSingletonProbability (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] :
    Measurable (crossoverSingletonProbability μ) :=
  ((μ.measurable_coe (range (unitCountVector (I:=I))).to_countable.measurableSet).ennreal_toReal).subtype_mk

private theorem measurableSet_unitCountVector_range :
    MeasurableSet (range (unitCountVector (I:=I))) :=
  (range (unitCountVector (I:=I))).to_countable.measurableSet

def crossoverSingletonLocationKernel (μ : Kernel Ω (I → ℕ)) : Kernel Ω (I → ℕ) where
  toFun x :=
    if (μ x) (range unitCountVector)=0 then Measure.dirac 0
    else ((μ x) (range unitCountVector))⁻¹ • (μ x).restrict (range unitCountVector)
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro S hS
    let U : Set (I → ℕ) := range unitCountVector
    have hM : Measurable (fun x ↦ μ x U) := μ.measurable_coe measurableSet_unitCountVector_range
    change Measurable (fun x ↦ (if μ x U=0 then Measure.dirac 0 else
      (μ x U)⁻¹ • (μ x).restrict U) S)
    simp_rw [apply_ite (fun ν : Measure (I → ℕ) ↦ ν S),Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply hS]
    exact Measurable.ite (measurableSet_eq_fun hM measurable_const) measurable_const
      (hM.inv.mul (μ.measurable_coe (hS.inter measurableSet_unitCountVector_range)))

instance (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] :
    IsMarkovKernel (crossoverSingletonLocationKernel μ) where
  isProbabilityMeasure x := by
    classical
    let U : Set (I → ℕ) := range unitCountVector
    change IsProbabilityMeasure (if μ x U=0 then Measure.dirac 0 else (μ x U)⁻¹ • (μ x).restrict U)
    split_ifs with h
    · infer_instance
    · constructor
      rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
        ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem smul_crossoverSingletonLocationKernel (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] (x : Ω) :
    (unitInterval.toNNReal (crossoverSingletonProbability μ x):ℝ≥0∞) •
      crossoverSingletonLocationKernel μ x = (μ x).restrict (range unitCountVector) := by
  classical
  let U : Set (I → ℕ) := range unitCountVector
  have hP : (unitInterval.toNNReal (crossoverSingletonProbability μ x):ℝ≥0∞)=μ x U := by
    rw [← ENNReal.ofReal_coe_nnreal,unitInterval.coe_toNNReal]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hP]
  change (μ x U) • (if μ x U=0 then Measure.dirac 0 else (μ x U)⁻¹ • (μ x).restrict U) =
    (μ x).restrict U
  split_ifs with h
  · rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
  · rw [smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

theorem crossoverSingletonLocationKernel_rate (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] (x : Ω) (i : I) :
    ((unitInterval.toNNReal (crossoverSingletonProbability μ x):ℝ≥0∞) *
      crossoverSingletonLocationKernel μ x {unitCountVector i}).toNNReal =
        (μ x {unitCountVector i}).toNNReal := by
  rw [← smul_eq_mul,← Measure.smul_apply,smul_crossoverSingletonLocationKernel,
    Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (mem_range_self i))]

end NHBandPoisson
