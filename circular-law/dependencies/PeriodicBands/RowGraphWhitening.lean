module

public import PeriodicBands.RowSubsetGraphVolume

/-! # Exact graph-volume factorization at a deterministic row restriction -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def rowGraphWhitening (D : Matrix ι ι ℂ) (I : Finset ι) : Matrix ι ι ℂ :=
  CFC.sqrt (selectedRowGram D I)

def whitenedComplement (D : Matrix ι ι ℂ) (I : Finset ι) : Matrix ι ι ℂ :=
  rowSubsetMatrix D Iᶜ * (rowGraphWhitening D I)⁻¹

theorem rowGraphWhitening_posDef (D : Matrix ι ι ℂ) (I : Finset ι) :
    (rowGraphWhitening D I).PosDef := by
  exact ((selectedRowGram_posDef D I).isStrictlyPositive.sqrt).posDef

theorem rowGraphWhitening_square (D : Matrix ι ι ℂ) (I : Finset ι) :
    rowGraphWhitening D I * rowGraphWhitening D I = selectedRowGram D I :=
  CFC.sqrt_mul_sqrt_self _ (selectedRowGram_posDef D I).posSemidef.nonneg

theorem selectedRowGram_complement_decomposition (D : Matrix ι ι ℂ) (I : Finset ι) :
    1 + D.conjTranspose * D = selectedRowGram D I +
      (rowSubsetMatrix D Iᶜ).conjTranspose * rowSubsetMatrix D Iᶜ := by
  have hAll : selectedRowGram D Finset.univ = 1 + D.conjTranspose * D := by
    rw [selectedRowGram_eq_masked_gram, rowSubsetMatrix_univ]
  have hComp : (rowSubsetMatrix D Iᶜ).conjTranspose * rowSubsetMatrix D Iᶜ =
      selectedRowGram D Iᶜ - 1 := by rw [selectedRowGram_eq_masked_gram]; abel
  rw [← hAll, hComp]
  unfold selectedRowGram
  have hPartition := Finset.sum_add_sum_compl I (fun i => Matrix.vecMulVec (star (D i)) (D i))
  rw [← hPartition]
  abel

theorem rowGraphWhitening_factorization (D : Matrix ι ι ℂ) (I : Finset ι) :
    1 + D.conjTranspose * D = rowGraphWhitening D I *
      (1 + (whitenedComplement D I).conjTranspose * whitenedComplement D I) * rowGraphWhitening D I := by
  let E := rowGraphWhitening D I
  let R := E⁻¹
  let B := rowSubsetMatrix D Iᶜ
  have hE := rowGraphWhitening_posDef D I
  have hDet : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit
  have hER : E * R = 1 := Matrix.mul_nonsing_inv E hDet
  have hRE : R * E = 1 := Matrix.nonsing_inv_mul E hDet
  have hRStar : R.conjTranspose = R := hE.inv.isHermitian
  have hMiddle : 1 + (whitenedComplement D I).conjTranspose * whitenedComplement D I =
      1 + R * (B.conjTranspose * B) * R := by
    simp only [whitenedComplement, Matrix.conjTranspose_mul]
    change 1 + (E⁻¹).conjTranspose * B.conjTranspose * (B * E⁻¹) = _
    rw [hRStar]
    noncomm_ring
  rw [hMiddle, selectedRowGram_complement_decomposition]
  change selectedRowGram D I + B.conjTranspose * B = E * (1 + R * (B.conjTranspose * B) * R) * E
  calc
    _ = E * E + B.conjTranspose * B := by rw [rowGraphWhitening_square]
    _ = E * E + (E * R) * (B.conjTranspose * B) * (R * E) := by rw [hER, hRE, one_mul, mul_one]
    _ = _ := by noncomm_ring

theorem row_graph_volume_exact_complement (D : Matrix ι ι ℂ) (I : Finset ι) :
    graphLogVolume D = selectedRowGraphValue D I + graphLogVolume (whitenedComplement D I) := by
  let E := rowGraphWhitening D I
  let C := whitenedComplement D I
  have hDet := congrArg Matrix.det (rowGraphWhitening_factorization D I)
  rw [Matrix.det_mul, Matrix.det_mul] at hDet
  have hSquare : E.det * E.det = (selectedRowGram D I).det := by
    rw [← Matrix.det_mul, rowGraphWhitening_square]
  have hComplex : (1 + D.conjTranspose * D).det =
      (selectedRowGram D I).det * (1 + C.conjTranspose * C).det := by
    calc
      _ = E.det * (1 + C.conjTranspose * C).det * E.det := hDet
      _ = (E.det * E.det) * (1 + C.conjTranspose * C).det := by ring
      _ = _ := by rw [hSquare]
  have hPositive := RCLike.pos_iff.mp (selectedRowGram_posDef D I).det_pos
  have hReal := congrArg Complex.re hComplex
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hPositive
  simp only [Complex.mul_re, hPositive.2, zero_mul, sub_zero] at hReal
  rw [graphLogVolume_eq_half_log_gramEnergy, graphLogVolume_eq_half_log_gramEnergy]
  unfold BernoulliLinearAlgebra.gramEnergy
  rw [hReal]
  rw [Real.log_mul hPositive.1.ne'
    (show (1 + C.conjTranspose * C).det.re ≠ 0 from (BernoulliLinearAlgebra.gramEnergy_pos C).ne')]
  dsimp only [selectedRowGraphValue, C]
  ring

end PeriodicBands
