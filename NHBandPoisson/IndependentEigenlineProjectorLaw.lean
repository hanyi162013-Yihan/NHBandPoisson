module

public import NHBandPoisson.DistinctBlockOrderedRowsLimit
public import NHBandPoisson.OrderedEigenlineProjectorThresholds

/-! The identity Gram gives independent Gaussian rows across all lines and
the full independent outer-product projector limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem map_stdGaussian_complexCoordinates_independentComplexCovariance :
    (stdGaussian (EuclideanSpace ℝ (I × Fin 2))).map
      (fun z ↦ complexValuesOfEuclidean (sampleGaussianAtCovariance (independentComplexCovariance I, z))) =
      Measure.pi (fun _ : I ↦ circularGaussian (1 / 2)) := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let a := standardComplexDirection (I := I)
  let K := independentComplexCovariance I
  let μ := Measure.pi (fun _ : I ↦ circularGaussian (1 / 2))
  let A := complexProjectionFamilyEuclidean a
  let B := complexValuesOfEuclidean (I := I)
  let S (z : V) := sampleGaussianAtCovariance (K, z)
  have hA : Measurable A := (continuous_complexProjectionFamilyEuclidean a).measurable
  have hB : Measurable B := continuous_complexValuesOfEuclidean.measurable
  have hS : Measurable S :=
    continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
  have hAmap : μ.map A = multivariateGaussian 0 K.val :=
    map_circularGaussian_pi_complexProjectionFamilyEuclidean (1 / 2) a
  have hSmap : (stdGaussian V).map S = multivariateGaussian 0 K.val :=
    map_stdGaussian_sampleGaussianAtCovariance K
  have hBA : B ∘ A = id := by
    funext z
    change complexValuesOfEuclidean (complexProjectionFamilyEuclidean a z) = z
    rw [complexValuesOfEuclidean_complexProjectionFamilyEuclidean]
    funext j
    simp [complexProjectionFamily, a, standardComplexDirection, ite_mul]
  change (stdGaussian V).map (B ∘ S) = μ
  rw [← Measure.map_map hB hS, hSmap, ← hAmap, Measure.map_map hB hA, hBA, Measure.map_id]

def independentCircularGaussianRowsLaw (I : Type*) [Fintype I] : Measure (ℕ → I → ℂ) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : I ↦ circularGaussian (1 / 2)))

instance isProbabilityMeasure_independentCircularGaussianRowsLaw :
    IsProbabilityMeasure (independentCircularGaussianRowsLaw I) := by
  unfold independentCircularGaussianRowsLaw
  infer_instance

def independentEigenlineProjectorRowsWithGeometryLaw {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) :
    ProbabilityMeasure (X × (ℕ × ℕ → I → ℂ)) := by
  let μ := (independentCircularGaussianRowsLaw I).map (complexProjectionRowProjectors (R := ℕ))
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      continuous_complexProjectionRowProjectors.measurable.aemeasurable).mpr
        isProbabilityMeasure_independentCircularGaussianRowsLaw
  exact ⟨(P : Measure X).prod μ, inferInstance⟩

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 7400000 in
theorem orderedGaussianProjectionProjectorGeometryLaw_map_independentComplexCovariance
    (P : ProbabilityMeasure X) :
    orderedGaussianProjectionProjectorGeometryLaw (P.map (fun x ↦ (x, independentComplexCovariance I))) =
      independentEigenlineProjectorRowsWithGeometryLaw (I := I) P := by
  let K := independentComplexCovariance I
  let A := X × GaussianCovarianceCone (I × Fin 2)
  let V := EuclideanSpace ℝ (I × Fin 2)
  let J (x : X) : A := (x, K)
  let Q := P.map J
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let M := independentCircularGaussianRowsLaw I
  let F := orderedComplexGaussianProjectionRowsReadout (X := X) (I := I)
  let R (z : V) := complexValuesOfEuclidean (sampleGaussianAtCovariance (K, z))
  let S (x : ℕ → V) r := R (x r)
  let T (p : X × (ℕ → I → ℂ)) := (p.1, complexProjectionRowProjectors p.2)
  have hJ : Measurable J := measurable_id.prodMk measurable_const
  have hR : Measurable R := continuous_complexValuesOfEuclidean.measurable.comp
    (continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id))
  have hS : Measurable S := measurable_pi_iff.mpr fun r ↦ hR.comp (measurable_pi_apply r)
  have hF : Measurable F := continuous_orderedComplexGaussianProjectionRowsReadout.measurable
  have hTC : Continuous T := continuous_fst.prodMk
    (continuous_complexProjectionRowProjectors.comp continuous_snd)
  have hSmap : ν.map S = M := by
    change (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)).map (fun x r ↦ R (x r)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hR)]
    exact congrArg Measure.infinitePi (funext fun _ ↦ map_stdGaussian_complexCoordinates_independentComplexCovariance)
  have hMap : ((Q : Measure A).prod ν).map F = (P : Measure X).prod M := by
    change (((P : Measure X).map J).prod ν).map F = _
    rw [← Measure.map_id (μ := ν), Measure.map_prod_map _ _ hJ measurable_id,
      Measure.map_map hF (hJ.prodMap measurable_id)]
    change ((P : Measure X).prod ν).map (Prod.map id S) = _
    rw [← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id, hSmap]
  apply ProbabilityMeasure.toMeasure_injective
  change (((Q : Measure A).prod ν).map F).map T =
    (P : Measure X).prod (M.map complexProjectionRowProjectors)
  rw [hMap]
  change ((P : Measure X).prod M).map (Prod.map id complexProjectionRowProjectors) = _
  have hProj : Measurable (complexProjectionRowProjectors (I := I) (R := ℕ)) :=
    continuous_complexProjectionRowProjectors.measurable
  calc
    _ = ((P : Measure X).map (id : X → X)).prod (M.map complexProjectionRowProjectors) :=
      (Measure.map_prod_map (P : Measure X) M measurable_id hProj).symm
    _ = _ := by rw [Measure.map_id]

end NHBandPoisson
