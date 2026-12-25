module

public import NHBandPoisson.ComplexWishartDeterminantMoments
public import NHBandPoisson.HermitianMatrixCoordinateSplit
public import Mathlib.Analysis.Matrix.Order

/-! Hermitian coordinates for the one-step Wishart change of variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

def complexWishartSchurRankOne {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of (fun i j ↦ conj (z i)*z j)

theorem continuous_complexWishartSchurRankOne (k : ℕ) :
    Continuous (complexWishartSchurRankOne (k := k)) :=
  continuous_matrix (fun i j ↦ (Complex.continuous_conj.comp (continuous_apply i)).mul (continuous_apply j))

theorem isHermitian_complexWishartSchurRankOne {k : ℕ} (z : Fin k → ℂ) :
    (complexWishartSchurRankOne z).IsHermitian := by
  ext i j
  change conj (conj (z j)*z i) = conj (z i)*z j
  rw [map_mul,starRingEnd_self_apply,mul_comm]

theorem isHermitian_complexWishartSchurExtension {k : ℕ} (r : ℝ) (z : Fin k → ℂ)
    {B : Matrix (Fin k) (Fin k) ℂ} (hB : B.IsHermitian) :
    (complexWishartSchurExtension r z B).IsHermitian := by
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · change conj (r : ℂ) = (r : ℂ)
    simp
  · change conj ((Real.sqrt r : ℂ)*conj (z j)) = (Real.sqrt r : ℂ)*z j
    simp
  · change conj ((Real.sqrt r : ℂ)*z i) = (Real.sqrt r : ℂ)*conj (z i)
    simp
  · change ((complexWishartSchurRankOne z + B)ᴴ) i j =
      (complexWishartSchurRankOne z + B) i j
    rw [Matrix.conjTranspose_add,isHermitian_complexWishartSchurRankOne z,hB]

theorem ae_complexWishartLaw_isHermitian (n k : ℕ) :
    ∀ᵐ A ∂complexWishartLaw n k, A.IsHermitian := by
  unfold complexWishartLaw
  have hHerm : MeasurableSet {A : Matrix (Fin k) (Fin k) ℂ | A.IsHermitian} :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet
  rw [ae_map_iff continuous_complexWishartColumnGram.measurable.aemeasurable hHerm]
  exact ae_of_all _ (fun _ ↦ Matrix.isHermitian_conjTranspose_mul_self _)

theorem measurableSet_hermitianMatrixOfCoordinates_posDef (k : ℕ) :
    MeasurableSet {x : HermitianMatrixCoordinates k | (hermitianMatrixOfCoordinates x).PosDef} := by
  have hPSD : MeasurableSet {x : HermitianMatrixCoordinates k | (hermitianMatrixOfCoordinates x).PosSemidef} :=
    (Matrix.posSemidef_is_closed (n := Fin k) (𝕜 := ℂ)).measurableSet.preimage
      (continuous_hermitianMatrixOfCoordinates k).measurable
  have hD : Measurable (fun x : HermitianMatrixCoordinates k ↦ (hermitianMatrixOfCoordinates x).det) :=
    (continuous_hermitianMatrixOfCoordinates k).matrix_det.measurable
  have hEq : {x : HermitianMatrixCoordinates k | (hermitianMatrixOfCoordinates x).PosDef} =
      {x : HermitianMatrixCoordinates k | (hermitianMatrixOfCoordinates x).PosSemidef} ∩
        {x : HermitianMatrixCoordinates k | (hermitianMatrixOfCoordinates x).det ≠ 0} := by
    ext x
    exact ⟨fun h ↦ ⟨h.posSemidef,h.posSemidef.posDef_iff_det_ne_zero.mp h⟩,
      fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
  rw [hEq]
  exact hPSD.inter ((measurableSet_singleton (0 : ℂ)).preimage hD).compl

theorem hermitianMatrixCoordinateSplit_schurExtension {k : ℕ} (r : ℝ) (z : Fin k → ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    hermitianMatrixCoordinateSplit k (hermitianMatrixReadout (complexWishartSchurExtension r z B)) =
      (r,(Real.sqrt r • z,hermitianMatrixReadout (complexWishartSchurRankOne z) +
        hermitianMatrixReadout B)) := by
  rw [← hermitianMatrixReadout_add]
  rfl

theorem trace_re_complexWishartSchurExtension {k : ℕ} (r : ℝ) (z : Fin k → ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    (complexWishartSchurExtension r z B).trace.re = r + directionLengthSq z + B.trace.re := by
  unfold Matrix.trace
  rw [Fin.sum_univ_succ,Complex.add_re]
  change r + (∑ i : Fin k, (conj (z i) * z i + B i i)).re = _
  simp only [Complex.re_sum,Complex.add_re,Finset.sum_add_distrib]
  have h (i : Fin k) : (conj (z i)*z i).re = ‖z i‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [h]
  simp [directionLengthSq,add_assoc,Matrix.diag_apply]

/-- For a positive pivot the split Hermitian coordinates invert the Schur extension. -/
theorem hermitianMatrixOfCoordinates_splitSchur {k : ℕ} {r : ℝ} (hr : 0 < r)
    (w : Fin k → ℂ) (x : HermitianMatrixCoordinates k) :
    let z := (Real.sqrt r)⁻¹ • w
    let B := hermitianMatrixOfCoordinates (x - hermitianMatrixReadout (complexWishartSchurRankOne z))
    hermitianMatrixOfCoordinates ((hermitianMatrixCoordinateSplitEquiv k).symm (r,(w,x))) =
      complexWishartSchurExtension r z B := by
  intro z B
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hScale : Real.sqrt r • z = w := by unfold z; rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  have hB : hermitianMatrixReadout (complexWishartSchurRankOne z) + hermitianMatrixReadout B = x := by
    rw [show B = _ from rfl,hermitianMatrixReadout_ofCoordinates]
    abel
  have hE : hermitianMatrixCoordinateSplitEquiv k
        (hermitianMatrixReadout (complexWishartSchurExtension r z B)) = (r,(w,x)) := by
    rw [hermitianMatrixCoordinateSplitEquiv_apply,hermitianMatrixCoordinateSplit_schurExtension,hScale,hB]
  rw [← hE,MeasurableEquiv.symm_apply_apply,hermitianMatrixOfCoordinates_readout]
  exact isHermitian_complexWishartSchurExtension r z (isHermitian_hermitianMatrixOfCoordinates _)

end NHBandPoisson
