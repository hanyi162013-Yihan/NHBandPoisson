module

public import NHBandPoisson.GinibreFrameOrderedClosure
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A constant row shift enforces exact closure, with the expected complex mean-coordinate Jacobian. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "M" => Matrix I I ℂ
local notation "V" => (I → ℂ)

def ginibreFrameRowMeanShift (E : J → M) (η : J → V) : V :=
  (-(∑ i, η i ᵥ* E i)) ᵥ* (∑ i, E i)⁻¹

theorem ginibreFrameRowMeanShift_closes (E : J → M) (η : J → V)
    (hE : IsUnit (∑ i, E i).det) :
    (∑ i, (η i+ginibreFrameRowMeanShift E η) ᵥ* E i)=0 := by
  simp only [add_vecMul,Finset.sum_add_distrib,← vecMul_sum]
  rw [ginibreFrameRowMeanShift,vecMul_vecMul,Matrix.nonsing_inv_mul _ hE,vecMul_one,add_neg_cancel]

theorem ginibreFrameRowMeanShift_unique (E : J → M) (η : J → V)
    (hE : IsUnit (∑ i, E i).det) (c : V)
    (hc : (∑ i, (η i+c) ᵥ* E i)=0) :
    c=ginibreFrameRowMeanShift E η := by
  simp only [add_vecMul,Finset.sum_add_distrib,← vecMul_sum] at hc
  have h : c ᵥ* (∑ i, E i) = -(∑ i, η i ᵥ* E i) := eq_neg_of_add_eq_zero_right hc
  rw [ginibreFrameRowMeanShift,← h,vecMul_vecMul,Matrix.mul_nonsing_inv _ hE,vecMul_one]

theorem isUnit_det_ginibreFrameRowWeight_sum (E : J → M) (d : J → I → ℝ)
    (hTri : ∀ i, (E i).IsLowerTriangular)
    (hDiag : ∀ i j, E i j j = Complex.ofReal (d i j)) (hPos : ∀ i j, 0 < d i j) :
    IsUnit (∑ i, E i).det := by
  have hT : (∑ i, E i).IsLowerTriangular := by
    intro i j hij
    simp [Matrix.sum_apply,hTri _ hij]
  have hD (j : I) : (∑ i, E i) j j=Complex.ofReal (∑ i, d i j) := by
    rw [Matrix.sum_apply,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hDiag i j
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_of_isLowerTriangular _ hT]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    rw [hD]
    exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos (fun i _ ↦ hPos i j) Finset.univ_nonempty).ne'

def ginibreFrameMeanWeight (E : J → M) : M :=
  Complex.ofReal ((n+1:ℝ)⁻¹) • ∑ i, E i

def ginibreFrameMeanLinear (E : J → M) : V →ₗ[ℝ] V :=
  ((ginibreFrameMeanWeight E).transpose.toLin').restrictScalars ℝ

theorem ginibreFrameMeanLinear_apply (E : J → M) (v : V) :
    ginibreFrameMeanLinear E v=v ᵥ* ginibreFrameMeanWeight E := by
  rw [ginibreFrameMeanLinear,LinearMap.restrictScalars_apply,Matrix.toLin'_apply,Matrix.mulVec_transpose]

theorem det_ginibreFrameMeanLinear (E : J → M) (d : J → I → ℝ)
    (hTri : ∀ i, (E i).IsLowerTriangular)
    (hDiag : ∀ i j, E i j j = Complex.ofReal (d i j)) :
    (ginibreFrameMeanLinear E).det = ∏ j, ((∑ i, d i j)/(n+1:ℝ))^2 := by
  let B := ginibreFrameMeanWeight E
  have hT : B.IsLowerTriangular := by
    intro i j hij
    simp [B,ginibreFrameMeanWeight,Matrix.sum_apply,hTri _ hij]
  have hD (j : I) : B j j=Complex.ofReal ((∑ i, d i j)/(n+1:ℝ)) := by
    change (ginibreFrameMeanWeight E) j j=_
    rw [ginibreFrameMeanWeight,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    simp only [hDiag,← Complex.ofReal_sum,← Complex.ofReal_mul,div_eq_inv_mul]
  rw [ginibreFrameMeanLinear,LinearMap.det_restrictScalars,LinearMap.det_toLin',
    Matrix.det_transpose,Algebra.norm_complex_eq]
  change Complex.normSq B.det=_
  rw [Matrix.det_of_isLowerTriangular _ hT]
  simp_rw [hD]
  rw [← Complex.ofReal_prod,Complex.normSq_ofReal,Finset.prod_pow]
  ring

theorem volume_map_ginibreFrameMeanLinear (E : J → M) (d : J → I → ℝ)
    (hTri : ∀ i, (E i).IsLowerTriangular)
    (hDiag : ∀ i j, E i j j = Complex.ofReal (d i j)) (hPos : ∀ i j, 0 < d i j) :
    (volume : Measure V).map (ginibreFrameMeanLinear E) =
      ENNReal.ofReal ((∏ j, ((∑ i, d i j)/(n+1:ℝ))^2)⁻¹) • volume := by
  have hD := det_ginibreFrameMeanLinear E d hTri hDiag
  have hProd : 0 < ∏ j, ((∑ i, d i j)/(n+1:ℝ))^2 :=
    Finset.prod_pos fun j _ ↦ pow_pos (div_pos
      (Finset.sum_pos (fun i _ ↦ hPos i j) Finset.univ_nonempty) (by positivity)) _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hD.symm ▸ hProd.ne'),hD,
    abs_of_pos (inv_pos.mpr hProd)]

end NHBandPoisson
