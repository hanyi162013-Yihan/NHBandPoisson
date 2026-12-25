module

public import NHBandPoisson.GinibreUnitaryAverageLoss
public import NHBandPoisson.SchurFlagRingOrdinaryFactors
public import NHBandPoisson.RingAmplitudeShares

/-! The exact ordinary lower block and its determinant gap in the cyclic Haar field. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

def ginibreRingAngularLower (Y : J → U) (i : J) : M :=
  ∑ j, ginibreRingOrdinaryWeight j i • (Y j).valᴴ

def ginibreRingAngularGap (Y : J → U) (i : J) : ℝ :=
  ginibreHilbertSchmidtSq (((Y ((finRotate (l+1)).symm i))⁻¹ * Y i).val-1) +
    ginibreHilbertSchmidtSq (((Y (finRotate (l+1) i))⁻¹ * Y i).val-1)

theorem ginibreRingAngularLower_eq_neighbors (hL : 3 ≤ l+1) (Y : J → U) (i : J) :
    ginibreRingAngularLower Y i =
      (1/3 : ℂ) • ((Y ((finRotate (l+1)).symm i)).valᴴ + (Y i).valᴴ +
        (Y (finRotate (l+1) i)).valᴴ) := by
  unfold ginibreRingAngularLower ginibreRingOrdinaryWeight
  have hs (j : J) : Adjacent j i ↔ Adjacent i j := ⟨adjacent_symm,adjacent_symm⟩
  simp_rw [hs,ite_smul,zero_smul,sum_if_adjacent_eq_neighbors hL]
  rw [Fin.sum_univ_three,smul_add,smul_add]
  simp [cycleNeighbor]

theorem ginibreRingAngularLower_mul_eq_average (hL : 3 ≤ l+1) (Y : J → U) (i : J) :
    ginibreRingAngularLower Y i * (Y i).val =
      ginibreUnitaryTripleAverage ((Y ((finRotate (l+1)).symm i))⁻¹ * Y i)
        1 ((Y (finRotate (l+1) i))⁻¹ * Y i) := by
  rw [ginibreRingAngularLower_eq_neighbors hL]
  simp only [ginibreUnitaryTripleAverage,Matrix.smul_mul,Matrix.add_mul,
    complexUnitary_conjTranspose_mul]
  rfl

private theorem norm_det_complexUnitary_ginibre (Y : U) : ‖Y.val.det‖=1 := by
  have h := congrArg Matrix.det (complexUnitary_conjTranspose_mul Y)
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] at h
  have h' := congrArg norm h
  change ‖conj Y.val.det * Y.val.det‖ = ‖(1 : ℂ)‖ at h'
  rw [norm_mul,Complex.norm_conj,norm_one] at h'
  nlinarith only [h',norm_nonneg Y.val.det]

private theorem ginibreHilbertSchmidtSq_nonneg (A : M) : 0 ≤ ginibreHilbertSchmidtSq A :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1

/-- The two adjacent angular increments force the exact (1/18) loss in
the determinant of the averaged ordinary lower block. -/
theorem norm_det_ginibreRingAngularLower_le (hL : 3 ≤ l+1) (Y : J → U) (i : J) :
    ‖(ginibreRingAngularLower Y i).det‖ ≤ Real.exp (-ginibreRingAngularGap Y i/18) := by
  let A : U := (Y ((finRotate (l+1)).symm i))⁻¹ * Y i
  let C : U := (Y (finRotate (l+1) i))⁻¹ * Y i
  have hE : ‖(ginibreRingAngularLower Y i).det‖ =
      ‖(ginibreUnitaryTripleAverage A 1 C).det‖ := by
    rw [← ginibreRingAngularLower_mul_eq_average hL Y i,Matrix.det_mul,norm_mul,
      norm_det_complexUnitary_ginibre,mul_one]
  rw [hE]
  apply (norm_det_ginibreUnitaryTripleAverage_le A 1 C).trans
  apply Real.exp_le_exp.mpr
  have hD : ginibreHilbertSchmidtSq ((1:M)-C.val) = ginibreHilbertSchmidtSq (C.val-1) := by
    rw [show (1:M)-C.val = -(C.val-1) by abel]
    simp only [ginibreHilbertSchmidtSq,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  change -(ginibreHilbertSchmidtSq (A.val-1) + ginibreHilbertSchmidtSq (A.val-C.val) +
    ginibreHilbertSchmidtSq ((1:M)-C.val))/18 ≤
      -(ginibreHilbertSchmidtSq (A.val-1)+ginibreHilbertSchmidtSq (C.val-1))/18
  rw [hD]
  linarith only [ginibreHilbertSchmidtSq_nonneg (A.val-C.val)]

end NHBandPoisson
