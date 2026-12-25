module

public import NHBandPoisson.ComplexGaussianSquaredMarkLaw
public import NHBandPoisson.GaussianRowGramNonsingular

/-! Independent circular Gaussian rows projected onto a common finite
direction family give independent complex Gaussian rows with the same Gram law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator NNReal ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]

def complexValuesOfEuclidean (z : EuclideanSpace ℝ (I × Fin 2)) : I → ℂ :=
  fun j ↦ Complex.mk (z (j, 0)) (z (j, 1))

theorem continuous_complexValuesOfEuclidean : Continuous (complexValuesOfEuclidean (I := I)) :=
  continuous_pi fun j ↦ Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) (j, 0)).prodMk
      (PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) (j, 1)))

variable {J : Type*} [Fintype J]

theorem complexValuesOfEuclidean_complexProjectionFamilyEuclidean (a : I → J → ℂ) (z : J → ℂ) :
    complexValuesOfEuclidean (complexProjectionFamilyEuclidean a z) = complexProjectionFamily a z := by
  funext j
  apply Complex.ext <;>
    simp [complexValuesOfEuclidean, complexProjectionFamilyEuclidean]

def complexProjectionRows (a : I → J → ℂ) (z : Matrix R J ℂ) : Matrix R I ℂ :=
  fun r ↦ complexProjectionFamily a (z r)

theorem continuous_complexProjectionRows_joint :
    Continuous (fun p : (I → J → ℂ) × Matrix R J ℂ ↦ complexProjectionRows p.1 p.2) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  exact (Complex.continuous_conj.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
    ((continuous_apply j).comp ((continuous_apply r).comp continuous_snd))

set_option maxHeartbeats 2800000 in
theorem map_circularGaussianRowArray_complexProjectionRows [DecidableEq J] (σ : ℝ≥0) (a : I → J → ℂ) :
    (circularGaussianRowArrayLaw R J σ).map (complexProjectionRows a) =
      (Measure.pi (fun _ : R ↦ stdGaussian (EuclideanSpace ℝ (I × Fin 2)))).map
        (fun z r ↦ complexValuesOfEuclidean (sampleGaussianAtCovariance (complexProjectionCovarianceCone σ a, z r))) := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let K := complexProjectionCovarianceCone σ a
  let ν := Measure.pi (fun _ : R ↦ multivariateGaussian (0 : V) K.val)
  let F (z : Matrix R J ℂ) r := complexProjectionFamilyEuclidean a (z r)
  let G (z : R → V) r := sampleGaussianAtCovariance (K, z r)
  let T (z : R → V) : Matrix R I ℂ := fun r ↦ complexValuesOfEuclidean (z r)
  have hF : MeasurePreserving F (circularGaussianRowArrayLaw R J σ) ν :=
    measurePreserving_pi _ _ fun _ ↦ ⟨(continuous_complexProjectionFamilyEuclidean a).measurable,
      map_circularGaussian_pi_complexProjectionFamilyEuclidean σ a⟩
  have hS : Measurable (fun z : V ↦ sampleGaussianAtCovariance (K, z)) :=
    continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
  have hG : MeasurePreserving G (Measure.pi (fun _ : R ↦ stdGaussian V)) ν :=
    measurePreserving_pi _ _ fun _ ↦ ⟨hS, map_stdGaussian_sampleGaussianAtCovariance K⟩
  have hT : Measurable T := Measurable.of_eval fun r ↦ continuous_complexValuesOfEuclidean.measurable.comp (measurable_pi_apply r)
  have hRead : complexProjectionRows (R := R) a = T ∘ F := by
    funext z r
    exact (complexValuesOfEuclidean_complexProjectionFamilyEuclidean a (z r)).symm
  rw [hRead, ← Measure.map_map hT hF.measurable, hF.map_eq]
  change ν.map T = (Measure.pi (fun _ : R ↦ stdGaussian V)).map (T ∘ G)
  rw [← Measure.map_map hT hG.measurable, hG.map_eq]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def gaussianComplexProjectionRowsReadout
    (p : (X × GaussianCovarianceCone (I × Fin 2)) × (R → EuclideanSpace ℝ (I × Fin 2))) :
    X × Matrix R I ℂ :=
  (p.1.1, fun r ↦ complexValuesOfEuclidean (sampleGaussianAtCovariance (p.1.2, p.2 r)))

theorem continuous_gaussianComplexProjectionRowsReadout :
    Continuous (gaussianComplexProjectionRowsReadout (X := X) (R := R) (I := I)) := by
  apply (continuous_fst.comp continuous_fst).prodMk
  exact continuous_pi fun r ↦ continuous_complexValuesOfEuclidean.comp
    (continuous_sampleGaussianAtCovariance.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_apply r).comp continuous_snd)))

def gaussianComplexProjectionRowsWithGeometryLaw (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) :
    ProbabilityMeasure (X × Matrix R I ℂ) :=
  observationLaw ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).prod
    (Measure.pi (fun _ : R ↦ stdGaussian (EuclideanSpace ℝ (I × Fin 2)))))
    continuous_gaussianComplexProjectionRowsReadout.measurable

theorem continuous_gaussianComplexProjectionRowsWithGeometryLaw [PseudoMetrizableSpace X] :
    Continuous (gaussianComplexProjectionRowsWithGeometryLaw (R := R) (I := I) (X := X)) := by
  let P : ProbabilityMeasure (R → EuclideanSpace ℝ (I × Fin 2)) :=
    ⟨Measure.pi (fun _ : R ↦ stdGaussian _), inferInstance⟩
  have hProd : Continuous (fun Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)) ↦ Q.prod P) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  exact (ProbabilityMeasure.continuous_map continuous_gaussianComplexProjectionRowsReadout).comp hProd

set_option maxHeartbeats 3500000 in
theorem observationLaw_complexProjectionRows_eq_gaussianComplexProjectionRowsWithGeometryLaw
    {Ω : Type*} [MeasurableSpace Ω] [DecidableEq J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℝ≥0)
    {g : Ω → X} (hg : Measurable g) {a : Ω → I → J → ℂ} (ha : Measurable a) :
    observationLaw (μ.prod (circularGaussianRowArrayLaw R J σ))
        ((hg.comp measurable_fst).prodMk (continuous_complexProjectionRows_joint.measurable.comp
          ((ha.comp measurable_fst).prodMk measurable_snd))) =
      gaussianComplexProjectionRowsWithGeometryLaw (R := R) (observationLaw μ
        (hg.prodMk ((continuous_complexProjectionCovarianceCone σ).measurable.comp ha))) := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let κ := Measure.pi (fun _ : R ↦ stdGaussian V)
  let ν := circularGaussianRowArrayLaw R J σ
  let K (x : Ω) := complexProjectionCovarianceCone σ (a x)
  let H (x : Ω) := (g x, K x)
  let F (p : Ω × Matrix R J ℂ) := complexProjectionRows (a p.1) p.2
  let T := gaussianComplexProjectionRowsReadout (X := X) (R := R) (I := I)
  let G (p : Ω × (R → V)) : Matrix R I ℂ := (T (H p.1, p.2)).2
  have hK : Measurable K := (continuous_complexProjectionCovarianceCone σ).measurable.comp ha
  have hH : Measurable H := hg.prodMk hK
  have hF : Measurable F := continuous_complexProjectionRows_joint.measurable.comp
    ((ha.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable T := continuous_gaussianComplexProjectionRowsReadout.measurable
  have hG : Measurable G := measurable_snd.comp (hT.comp (hH.prodMap measurable_id))
  have hFibre : ∀ᵐ x ∂μ, ν.map (fun z ↦ F (x, z)) = κ.map (fun z ↦ G (x, z)) :=
    ae_of_all _ (fun x ↦ map_circularGaussianRowArray_complexProjectionRows σ (a x))
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.prod ν).map (fun p ↦ (g p.1, F p)) = ((μ.map H).prod κ).map T
  have hProd : (μ.map H).prod κ = (μ.prod κ).map (Prod.map H id) := by
    rw [← Measure.map_prod_map μ κ hH measurable_id, Measure.map_id]
  rw [hProd, Measure.map_map hT (hH.prodMap measurable_id)]
  exact map_prod_of_matching_fibre_laws μ ν κ hg hF hG hFibre

end NHBandPoisson
