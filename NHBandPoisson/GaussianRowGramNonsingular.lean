module

public import NHBandPoisson.PolarNormalizedComplexRows
public import NHBandPoisson.PolynomialNull
public import NHBandPoisson.IndependentEntryGroups

/-! A rectangular circular Gaussian array has a nonsingular row Gram
matrix whenever the number of available columns covers the rows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Matrix ComplexOrder NNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def circularGaussianRowArrayLaw (I J : Type*) [Fintype I] [Fintype J] (σ : ℝ≥0) :
    Measure (Matrix I J ℂ) :=
  Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ circularGaussian σ))

instance (σ : ℝ≥0) : IsProbabilityMeasure (circularGaussianRowArrayLaw I J σ) := by
  unfold circularGaussianRowArrayLaw
  have hRow : IsProbabilityMeasure (Measure.pi (fun _ : J ↦ circularGaussian σ)) := by infer_instance
  refine ⟨?_⟩
  change (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ circularGaussian σ))) Set.univ = 1
  rw [Measure.pi_univ]
  simp only [measure_univ, Finset.prod_const_one]

theorem nullSingletonClass_circularGaussian {σ : ℝ≥0} (hσ : σ ≠ 0) :
    NullSingletonClass (circularGaussian σ) := by
  rw [circularGaussian_eq_withDensity hσ]
  exact ⟨fun z ↦ withDensity_absolutelyContinuous _ _ (measure_singleton z)⟩

set_option maxHeartbeats 2400000 in
theorem ae_gaussianRowArray_submatrix_det_ne_zero {σ : ℝ≥0} (hσ : σ ≠ 0) (e : I ↪ J) :
    ∀ᵐ z ∂circularGaussianRowArrayLaw I J σ, (z.submatrix id e).det ≠ 0 := by
  let : NullSingletonClass (circularGaussian σ) := nullSingletonClass_circularGaussian hσ
  let M : Matrix I I (MvPolynomial (I × J) ℂ) := fun i j ↦ MvPolynomial.X (i, e j)
  let p := M.det
  have hEval (x : I × J → ℂ) : MvPolynomial.eval x p = Matrix.det (fun i j : I ↦ x (i, e j) : Matrix I I ℂ) := by
    unfold p
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact MvPolynomial.eval_X (i, e j)
  have hP : p ≠ 0 := by
    let x (q : I × J) : ℂ := if q.2 = e q.1 then 1 else 0
    have hM : (fun i j : I ↦ x (i, e j) : Matrix I I ℂ) = (1 : Matrix I I ℂ) := by
      ext i j
      change (if e j = e i then 1 else (0 : ℂ)) = (1 : Matrix I I ℂ) i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply, e.injective.eq_iff, eq_comm]
    intro h
    have hZero := hEval x
    rw [h, map_zero, hM, Matrix.det_one] at hZero
    exact zero_ne_one hZero
  let E := entryGroupsMeasurableEquiv (X := ℂ) (Equiv.sigmaEquivProd I J).symm
  have hE := measurePreserving_entryGroups (Equiv.sigmaEquivProd I J).symm (circularGaussian σ)
  have hLaw := (hE.symm E).quasiMeasurePreserving.ae (ae_eval_ne_zero_pi (circularGaussian σ) p hP)
  filter_upwards [hLaw] with z hz
  change MvPolynomial.eval (E.symm z) p ≠ 0 at hz
  rw [hEval] at hz
  exact hz

theorem posDef_complexRowGram_of_submatrix_det_ne_zero (z : Matrix I J ℂ) (e : I ↪ J)
    (h : (z.submatrix id e).det ≠ 0) :
    (complexRowGram z).PosDef := by
  let A := z.submatrix id e
  have hA : Aᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    simpa using h
  have hInj : Injective (fun x : I → ℂ ↦ zᴴ *ᵥ x) := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_det_ne_zero hA
    exact congrArg (fun w : J → ℂ ↦ w ∘ e) hxy
  have hZ := Matrix.PosDef.conjTranspose_mul_self zᴴ hInj
  rw [Matrix.conjTranspose_conjTranspose] at hZ
  exact hZ

theorem ae_gaussianRowArray_complexRowGram_det_isUnit {σ : ℝ≥0} (hσ : σ ≠ 0) (e : I ↪ J) :
    ∀ᵐ z ∂circularGaussianRowArrayLaw I J σ, IsUnit (complexRowGram z).det := by
  filter_upwards [ae_gaussianRowArray_submatrix_det_ne_zero hσ e] with z hz
  exact (Matrix.isUnit_iff_isUnit_det _).mp (posDef_complexRowGram_of_submatrix_det_ne_zero z e hz).isUnit

end NHBandPoisson
