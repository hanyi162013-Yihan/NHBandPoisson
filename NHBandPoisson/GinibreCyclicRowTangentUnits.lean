module

public import NHBandPoisson.GinibreCyclicRowAdditiveScale

/-! The additive row scale is the scalar tangent partition for its
real and imaginary coordinates with the Frobenius volume factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

namespace NHBandPoisson

def ginibreCyclicAdditiveRowScale (k n : ℕ) (q W : ℝ) : ℝ :=
  let K := ginibreCyclicComplexRowCovariance n q W
  let S := K ⊗ₖ (1:Matrix (Fin k) (Fin k) ℂ)
  let Q := gaussianConstraintCovariance S
    (ginibreRowConstraintMatrix (fun _ : Fin (n+1) ↦ (1:Matrix (Fin k) (Fin k) ℂ)))
  gaussianProperComplexDensity Q 0/gaussianProperComplexDensity S 0

private theorem ginibreScalarTangentShearUnit {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    (ginibreScalarTangentPartition n q W).toReal^2/(2:ℝ)^n =
      Real.pi^n*(ginibreCyclicComplexRowCovariance n q W).det.re/
        (∑ i, ∑ j, ginibreCyclicComplexRowCovariance n q W i j).re := by
  let L := (n+1:ℝ)
  let D := ginibreTangentFourierDeterminant n q
  have hD : 0<D := ginibreTangentFourierDeterminant_pos hq hδ hδ' hBulk n
  have hL : 0<L := by unfold L; positivity
  have hZ := ginibreScalarTangentPartition_eq_pinnedDet (n:=n) hq hδ hδ' hBulk hW
  rw [det_ginibrePinnedTangentHessian] at hZ
  rw [hZ,ENNReal.toReal_ofReal (by positivity),mul_pow,inv_pow,Real.sq_sqrt (by positivity),
    ← pow_mul,Nat.mul_comm n 2,pow_mul,Real.sq_sqrt (by positivity),
    mul_div_assoc,← div_pow]
  rw [mul_div_assoc (Real.pi^n),det_to_sum_entries_ginibreCyclicComplexRowCovariance hq hδ hδ' hBulk hW n]
  have he : 2*Real.pi/W/2=Real.pi/W := by ring
  rw [he,inv_div,div_eq_mul_inv Real.pi W,mul_pow]
  ring

theorem ginibreCyclicAdditiveRowScale_eq_tangentUnits {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (k n : ℕ) :
    ginibreCyclicAdditiveRowScale k n q W =
      ((ginibreScalarTangentPartition n q W).toReal^2/(2:ℝ)^n)^k := by
  let K := ginibreCyclicComplexRowCovariance n q W
  let s := (∑ i, ∑ j, K i j).re
  let d := K.det.re
  have hK : K.PosDef := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hReal : (d:ℂ)=K.det := by
    have hi := (Complex.nonneg_iff.mp hK.det_pos.le).2
    exact Complex.ext (Complex.ofReal_re _) (by simpa only [Complex.ofReal_im] using hi)
  have hSum : (s:ℂ)=∑ i, ∑ j, K i j := by
    change (((∑ i, ∑ j, ginibreCyclicComplexRowCovariance n q W i j).re:ℝ):ℂ) =
      ∑ i, ∑ j, ginibreCyclicComplexRowCovariance n q W i j
    rw [sum_entries_ginibreCyclicComplexRowCovariance hq hδ hδ' hBulk hW,Complex.ofReal_re]
  have hDet : (K ⊗ₖ (1:Matrix (Fin k) (Fin k) ℂ)).det.re=d^k := by
    rw [Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,Fintype.card_fin,← hReal,
      ← Complex.ofReal_pow,Complex.ofReal_re]
  have hAdd : ((∑ i, ∑ j, K i j) • (1:Matrix (Fin k) (Fin k) ℂ)).det.re=s^k := by
    rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,← hSum,← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hs : 0<s := by
    change 0<(∑ i, ∑ j, ginibreCyclicComplexRowCovariance n q W i j).re
    rw [sum_entries_ginibreCyclicComplexRowCovariance hq hδ hδ' hBulk hW,Complex.ofReal_re]
    have h : 0<2*(1-q)/3 := by linarith
    positivity
  rw [ginibreScalarTangentShearUnit hq hδ hδ' hBulk hW]
  unfold ginibreCyclicAdditiveRowScale
  dsimp only
  rw [gaussianProperComplexDensity_zero,gaussianProperComplexDensity_zero,
    ginibreRowConstraintCovariance_additive,Fintype.card_fin]
  change (Real.pi^k*((∑ i, ∑ j, K i j) • (1:Matrix (Fin k) (Fin k) ℂ)).det.re)⁻¹ /
    (Real.pi^Fintype.card (Fin (n+1) × Fin k)*(K ⊗ₖ (1:Matrix (Fin k) (Fin k) ℂ)).det.re)⁻¹ =
      (Real.pi^n*d/s)^k
  rw [hDet,hAdd,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.add_mul,one_mul,pow_add,
    pow_mul,inv_div_inv,div_pow,mul_pow]
  field_simp

end NHBandPoisson
