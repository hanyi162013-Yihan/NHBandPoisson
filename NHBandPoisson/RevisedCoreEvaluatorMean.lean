module

public import NHBandPoisson.RevisedCoreCommonBasis
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Least squares evaluation on the two end windows. The operator uses
only the original interior coordinates. The change of basis in the
Gaussian estimate can be made after fixing those coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate ENNReal

namespace NHBandPoisson

variable {W : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

def revisedCoreEvaluator (P : Matrix I J ℂ) (V : Fin 2 → M) (b : Fin 2) : Matrix I J ℂ :=
  P * (revisedCoreGram V)⁻¹ * (V b)ᴴ

omit [Fintype I] in
theorem revisedCoreEvaluator_apply (P : Matrix I J ℂ) (V : Fin 2 → M)
    (hV : IsUnit (revisedCoreGram V).det) (x : J → ℂ) :
    P *ᵥ x = revisedCoreEvaluator P V 0 *ᵥ (V 0 *ᵥ x) +
      revisedCoreEvaluator P V 1 *ᵥ (V 1 *ᵥ x) := by
  unfold revisedCoreEvaluator
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.add_mulVec,
    Matrix.mul_assoc _ (V 0)ᴴ,Matrix.mul_assoc _ (V 1)ᴴ,← Matrix.mul_add]
  change _ = (P * (revisedCoreGram V)⁻¹ * revisedCoreGram V) *ᵥ x
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ hV]

omit [DecidableEq J] in
theorem revisedCore_trace_mass (A : Matrix I J ℂ) :
    (A * Aᴴ).trace.re = matrixSquareMass A := by
  change Complex.reCLM (∑ i, ∑ j, A i j * star (A i j)) = _
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    change (A i j * conj (A i j)).re = ‖A i j‖^2
    rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem revisedCoreEvaluator_mass (P : Matrix I J ℂ) (V : Fin 2 → M)
    (T : M) (hT : revisedCoreGram (fun b ↦ V b * T) = 1)
    (hT' : T * Tᴴ = (revisedCoreGram V)⁻¹) (b : Fin 2) :
    matrixSquareMass (revisedCoreEvaluator P V b) ≤ matrixSquareMass (P*T) := by
  let A := P*T
  let D (k : Fin 2) := V k*T
  have he (k : Fin 2) : revisedCoreEvaluator P V k = A * (D k)ᴴ := by
    simp only [revisedCoreEvaluator,← hT',A,D,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hsum : matrixSquareMass (A*(D 0)ᴴ) + matrixSquareMass (A*(D 1)ᴴ) =
      matrixSquareMass A := by
    have h (k : Fin 2) : A*(D k)ᴴ*(A*(D k)ᴴ)ᴴ = A*((D k)ᴴ*D k)*Aᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← revisedCore_trace_mass,← revisedCore_trace_mass,← revisedCore_trace_mass,
      ← Complex.add_re,← Matrix.trace_add,h,h,← Matrix.add_mul,← Matrix.mul_add]
    change (A * revisedCoreGram (fun b ↦ V b * T) * Aᴴ).trace.re = _
    rw [hT,Matrix.mul_one]
  rw [he]
  fin_cases b
  · exact (le_add_of_nonneg_right (matrixSquareMass_nonneg _)).trans_eq hsum
  · exact (le_add_of_nonneg_left (matrixSquareMass_nonneg _)).trans_eq hsum

local notation "R" => Site W 2

theorem revisedCoreRestrict_mul (V : Fin 2 → BandMatrix W 2) (X T : BandMatrix W 2) :
    revisedCoreRestrict (fun b ↦ V b * T) X = revisedCoreRestrict V X * T := by
  ext i j
  change (X i ᵥ* (V i.1 * T)) j = ((X i ᵥ* V i.1) ᵥ* T) j
  rw [Matrix.vecMul_vecMul]

theorem revisedCoreGram_unit (V : Fin 2 → BandMatrix W 2) (X : BandMatrix W 2)
    (h : (revisedCoreRestrict V X).det ≠ 0) : IsUnit (revisedCoreGram V).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let B := Matrix.fromRows (V 0) (V 1)
  have he : revisedCoreGram V = Bᴴ * B := by
    unfold B
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows]
    rfl
  have hz : B *ᵥ (x-y) = 0 := by
    rw [← Matrix.conjTranspose_mul_self_mulVec_eq_zero,← he,Matrix.mulVec_sub,hxy,sub_self]
  have hm (b : Fin 2) : V b *ᵥ (x-y) = 0 := by
    funext i
    fin_cases b
    · exact congrFun hz (Sum.inl i)
    · exact congrFun hz (Sum.inr i)
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective_of_det_ne_zero h
  rw [Matrix.mulVec_zero]
  funext i
  change (X i ᵥ* V i.1) ⬝ᵥ (x-y) = 0
  rw [← Matrix.dotProduct_mulVec,hm,dotProduct_zero]

/-- The conditional estimate for both evaluation operators, without any
basis normalization assumptions on the original boundary traces. -/
theorem revisedCoreEvaluator_mean (hW : 0 < W) (P : Matrix I R ℂ)
    (V : Fin 2 → BandMatrix W 2)
    (hdet : ∀ᵐ X ∂revisedCoreEndLaw W, (revisedCoreRestrict V X).det ≠ 0) (b : Fin 2) :
    ENNReal.ofReal (Real.sqrt (matrixSquareMass (revisedCoreEvaluator P V b))) *
      ENNReal.ofReal ((W:ℝ)/16) ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ X,
        ENNReal.ofReal ‖revisedCoreImage P i (revisedCoreRestrict V X)⁻¹‖ ∂revisedCoreEndLaw W := by
  obtain ⟨X,hX⟩ := hdet.exists
  have hg := revisedCoreGram_unit V X hX
  obtain ⟨T,hT,hT',ho⟩ := revisedCoreGram_diagonalize V hg
  obtain ⟨d,hd,hD⟩ := revisedCoreGram_scales _ hT ho
  have hu : IsUnit T.det := Matrix.isUnit_det_of_left_inverse
    ((revisedCoreGram_mul V T).symm.trans hT)
  have hdet' : ∀ᵐ Z ∂revisedCoreEndLaw W,
      (revisedCoreRestrict (fun k ↦ V k * T) Z).det ≠ 0 := by
    filter_upwards [hdet] with Z hZ
    rw [revisedCoreRestrict_mul,Matrix.det_mul]
    exact mul_ne_zero hZ hu.ne_zero
  have he (i : R) (Z : BandMatrix W 2) :
      revisedCoreImage (P*T) i (revisedCoreRestrict (fun k ↦ V k * T) Z)⁻¹ =
      revisedCoreImage P i (revisedCoreRestrict V Z)⁻¹ := by
    unfold revisedCoreImage
    rw [revisedCoreRestrict_mul,Matrix.mul_inv_rev,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  have h := revisedCore_restricted_lower hW _ d hd hD hdet' (P*T)
  simp_rw [he] at h
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.sqrt_le_sqrt (revisedCoreEvaluator_mass P V T hT hT' b))) _) h

end NHBandPoisson
