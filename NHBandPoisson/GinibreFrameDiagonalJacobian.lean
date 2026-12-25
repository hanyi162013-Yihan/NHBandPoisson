module

public import NHBandPoisson.GinibreFrameFreeDiagonalPrefix
public import NHBandPoisson.GinibreFrameJacobianStability

/-! The full closing Jacobian is an explicit product over the diagonal prefix differences. -/

@[expose] public noncomputable section

open Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameDiagonalDifference (x : Fin n → X) (i : J) (p : FlagLowerEntry k) : ℝ :=
  ginibreFrameFreeDiagonalPrefix x p.2.val i-ginibreFrameFreeDiagonalPrefix x p.1 i

def ginibreFrameDiagonalJacobian (x : Fin n → X) : ℝ :=
  ∏ p : FlagLowerEntry k,
    ((ginibreFrameSiteMean (fun i ↦ Real.exp (ginibreFrameDiagonalDifference x i p)))^2)⁻¹

theorem ginibreFrameClosingRowJacobian_eq_realRowJacobian
    (a : Fin n → ℝ) (x : Fin n → X) :
    ginibreFrameClosingRowJacobian a x =
      ENNReal.ofReal (ginibreFrameRowJacobian (ginibreFrameClosingRowWeightExponent a x)) := by
  let E := ginibreFrameClosingRowWeight a x
  let u := ginibreFrameClosingRowWeightExponent a x
  have hDet : Complex.normSq (ginibreFrameMeanWeight E).det =
      ∏ j, ((∑ i, Real.exp (u i j))/(n+1:ℝ))^2 := by
    rw [← show (ginibreFrameMeanLinear E).det=Complex.normSq (ginibreFrameMeanWeight E).det by
      rw [ginibreFrameMeanLinear,LinearMap.det_restrictScalars,LinearMap.det_toLin',
        Matrix.det_transpose,Algebra.norm_complex_eq]
      rfl]
    exact det_ginibreFrameMeanLinear E (fun i b ↦ Real.exp (u i b))
      (fun i ↦ (ginibreFrameClosingRowWeight_lower_and_diag a x i).1)
      (fun i b ↦ (ginibreFrameClosingRowWeight_lower_and_diag a x i).2 b)
  unfold ginibreFrameClosingRowJacobian ginibreFrameRowJacobian
  change ENNReal.ofReal (Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹=_
  rw [hDet]
  rfl

theorem ginibreFrameDiagonalDifference_assemble_last
    (x : Fin n → X) (a : Fin n → ℝ) (z : Fin n → I → ℂ) (i : J) (b : I) :
    ginibreFrameDiagonalDifference (ginibreFrameRankAssemble x a z) i (hermitianLastUpperEntry b) =
      ginibreFrameClosingRowWeightExponent a x i b := by
  change ginibreFrameFreeDiagonalPrefix (ginibreFrameRankAssemble x a z) (Fin.last k) i-
    ginibreFrameFreeDiagonalPrefix (ginibreFrameRankAssemble x a z) b.castSucc i=_
  rw [ginibreFrameFreeDiagonalPrefix_assemble_last,ginibreFrameFreeDiagonalPrefix_assemble_castSucc,
    ginibreFrameClosingRowWeightExponent_eq_free]

theorem ginibreFrameDiagonalDifference_assemble_leading
    (x : Fin n → X) (a : Fin n → ℝ) (z : Fin n → I → ℂ) (i : J) (p : FlagLowerEntry k) :
    ginibreFrameDiagonalDifference (ginibreFrameRankAssemble x a z) i (hermitianLeadingUpperEntry p) =
      ginibreFrameDiagonalDifference x i p := by
  change ginibreFrameFreeDiagonalPrefix (ginibreFrameRankAssemble x a z) p.2.val.castSucc i-
    ginibreFrameFreeDiagonalPrefix (ginibreFrameRankAssemble x a z) p.1.castSucc i=_
  rw [ginibreFrameFreeDiagonalPrefix_assemble_castSucc,ginibreFrameFreeDiagonalPrefix_assemble_castSucc]
  rfl

theorem ginibreFrameDiagonalJacobian_assemble
    (x : Fin n → X) (a : Fin n → ℝ) (z : Fin n → I → ℂ) :
    ginibreFrameDiagonalJacobian (ginibreFrameRankAssemble x a z) =
      ginibreFrameDiagonalJacobian x *
        ginibreFrameRowJacobian (ginibreFrameClosingRowWeightExponent a x) := by
  let y := ginibreFrameRankAssemble x a z
  let f (p : FlagLowerEntry (k+1)) :=
    ((ginibreFrameSiteMean (fun i ↦ Real.exp (ginibreFrameDiagonalDifference y i p)))^2)⁻¹
  let e := hermitianLastUpperEntrySplit k
  have h := e.prod_comp f
  rw [Fintype.prod_sum_type] at h
  change (∏ j : I, f (hermitianLastUpperEntry j)) *
    (∏ p : FlagLowerEntry k, f (hermitianLeadingUpperEntry p)) = ∏ p, f p at h
  change (∏ p, f p)=_
  rw [← h,mul_comm]
  unfold f y ginibreFrameDiagonalJacobian ginibreFrameRowJacobian
  simp only [ginibreFrameDiagonalDifference_assemble_last,ginibreFrameDiagonalDifference_assemble_leading,
    ← Finset.prod_inv_distrib]

theorem ginibreFrameDiagonalJacobian_pos (x : Fin n → X) :
    0<ginibreFrameDiagonalJacobian x := by
  unfold ginibreFrameDiagonalJacobian
  apply Finset.prod_pos
  intro i _
  apply inv_pos.mpr
  exact pow_pos (div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) (by positivity)) _

theorem ginibreFrameSuccessiveClosure_jacobian_eq_diagonal
    (n k : ℕ) (x : Fin n → HermitianMatrixCoordinates k) :
    (ginibreFrameSuccessiveClosure n k x).2=ENNReal.ofReal (ginibreFrameDiagonalJacobian x) := by
  induction k with
  | zero =>
    have : IsEmpty (FlagLowerEntry 0) := ⟨fun p ↦ Fin.elim0 p.1⟩
    simp [ginibreFrameSuccessiveClosure,ginibreFrameDiagonalJacobian]
  | succ k ih =>
    let p := ginibreFrameRankReadout x
    let c := ginibreFrameSuccessiveClosure n k p.1
    let a := p.2.1
    let z := p.2.2
    have hx : ginibreFrameRankAssemble p.1 a z=x := ginibreFrameRankAssemble_readout x
    rw [← hx,ginibreFrameSuccessiveClosure_assemble,ginibreFrameDiagonalJacobian_assemble]
    change c.2*ginibreFrameClosingRowJacobian a c.1=_
    have hW : ginibreFrameClosingRowWeightExponent a c.1=ginibreFrameClosingRowWeightExponent a p.1 := by
      funext i b
      rw [ginibreFrameClosingRowWeightExponent_eq_free,ginibreFrameClosingRowWeightExponent_eq_free]
      congr 1
      exact ginibreFrameFreeDiagonalPrefix_successiveClosure p.1 b i
    rw [show c.2=ENNReal.ofReal (ginibreFrameDiagonalJacobian p.1) from ih p.1,
      ginibreFrameClosingRowJacobian_eq_realRowJacobian,hW,
      ENNReal.ofReal_mul (ginibreFrameDiagonalJacobian_pos p.1).le]

end NHBandPoisson
