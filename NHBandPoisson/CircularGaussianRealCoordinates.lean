module

public import NHBandPoisson.RectangularGaussianMatrixLaw
public import NHBandPoisson.IndependentEntryGroups
public import NHBandPoisson.EntryDensity

/-! Independent circular coordinates arise from the real Euclidean
standard Gaussian by grouping its real coordinate pairs. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

def realPairAsCircular (σ : ℝ≥0) (x : Fin 2 → ℝ) : ℂ :=
  Complex.mk (Real.sqrt σ * x 0) (Real.sqrt σ * x 1)

theorem measurePreserving_realPairAsCircular (σ : ℝ≥0) :
    MeasurePreserving (realPairAsCircular σ) (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1))
      (circularGaussian σ) := by
  let c := Real.sqrt σ
  let S (x : ℝ) := c * x
  have hS : MeasurePreserving S (gaussianReal 0 1) (gaussianReal 0 σ) := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    change (gaussianReal 0 1).map (c * ·) = gaussianReal 0 σ
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    exact Real.sq_sqrt σ.coe_nonneg
  have hC : MeasurePreserving Complex.equivRealProdCLM.symm ((gaussianReal 0 σ).prod (gaussianReal 0 σ))
      (circularGaussian σ) := ⟨Complex.equivRealProdCLM.symm.continuous.measurable, rfl⟩
  exact hC.comp ((hS.prod hS).comp (measurePreserving_finTwoArrow (gaussianReal 0 1)))

def circularCoordinatesOfStandardGaussian {J : Type*} (σ : ℝ≥0)
    (x : EuclideanSpace ℝ (J × Fin 2)) (j : J) : ℂ :=
  realPairAsCircular σ (fun k ↦ x (j, k))

theorem measurePreserving_circularCoordinatesOfStandardGaussian {J : Type*} [Fintype J] [DecidableEq J]
    (σ : ℝ≥0) :
    MeasurePreserving (circularCoordinatesOfStandardGaussian (J := J) σ)
      (stdGaussian (EuclideanSpace ℝ (J × Fin 2))) (Measure.pi (fun _ : J ↦ circularGaussian σ)) := by
  let f := circularCoordinatesOfStandardGaussian (J := J) σ
  have hf : Measurable f := Measurable.of_eval fun j ↦ (measurePreserving_realPairAsCircular σ).measurable.comp
    (Measurable.of_eval fun k ↦ (PiLp.continuous_apply 2 (fun _ : J × Fin 2 ↦ ℝ) (j, k)).measurable)
  refine ⟨hf, ?_⟩
  let e := (Equiv.sigmaEquivProd J (Fin 2)).symm
  let R := entryGroupsMeasurableEquiv (X := ℝ) e
  have hR := measurePreserving_entryGroups e (gaussianReal 0 1)
  have hP : MeasurePreserving (fun a : J → Fin 2 → ℝ ↦ fun j ↦ realPairAsCircular σ (a j))
      (Measure.pi (fun _ : J ↦ Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)))
      (Measure.pi (fun _ : J ↦ circularGaussian σ)) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_realPairAsCircular σ
  rw [← map_pi_eq_stdGaussian, Measure.map_map hf (PiLp.continuous_toLp 2 _).measurable]
  exact (hP.comp hR).map_eq

end NHBandPoisson
