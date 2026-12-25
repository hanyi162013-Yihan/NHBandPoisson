module

public import NHBandPoisson.BridgeVarianceLimitPolynomialMoment
public import NHBandPoisson.RealPolynomialMomentDeterminant

/-! Eliminating the last row and column in the reciprocal moment matrix
gives the border determinant as a scalar times a diagonal rescaling. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

set_option maxHeartbeats 3900000 in
theorem bridgeVarianceMoment_determinant_ratio_eq_product {a : ℝ} (ha : 0 < a) (d : ℕ) :
    let L := bridgeVarianceLimitPolynomialMoment a
    (realPolynomialMomentGram (leadingPolynomialMomentIndex d) L).det/
      (realPolynomialMomentGram (Fin.val : Fin d → ℕ) L).det =
      (a^(2*d+2)/(4*(d:ℝ)+3))*
        (∏ i : Fin d, (2*((d:ℝ)-(i.val:ℝ)))/(2*(d:ℝ)+2*(i.val:ℝ)+3))^2 := by
  intro L
  let H (i j : ℕ) := L (X^(i+j))
  let u (i : ℕ) := a^(i+1)
  let v (i j : ℕ) := 2*(i:ℝ)+2*(j:ℝ)+3
  let f (i : Fin d) := (2*((d:ℝ)-(i.val:ℝ)))/v i.val d
  let F := Matrix.diagonal f
  let A := realPolynomialMomentGram (Fin.val : Fin d → ℕ) L
  let B : Matrix (Fin d) Unit ℝ := fun i _ ↦ H i.val d
  let C : Matrix Unit (Fin d) ℝ := fun _ i ↦ H d i.val
  let D : Matrix Unit Unit ℝ := fun _ _ ↦ H d d
  let T : Matrix (Fin d) Unit ℝ := fun i _ ↦ -(H i.val d/H d d)
  have hv (i j : ℕ) : 0 < v i j := by unfold v; positivity
  have hu (i : ℕ) : 0 < u i := pow_pos ha _
  have hH (i j : ℕ) : H i j = u i*u j/v i j := by
    unfold H L u v
    rw [bridgeVarianceLimitPolynomialMoment_X_pow,← pow_add]
    push_cast
    have he : i+j+2 = i+1+(j+1) := by omega
    rw [he]
    ring
  have hHdd : 0 < H d d := by rw [hH]; positivity [hu d,hv d d]
  have hCancel : T*D+B = 0 := by
    ext i q
    rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_unique]
    change -(H i.val d/H d d)*H d d+H i.val d = 0
    rw [neg_mul,div_mul_cancel₀ _ hHdd.ne',neg_add_cancel]
  have hSchur : A+T*C = F*A*F := by
    ext i j
    rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_unique]
    change H i.val j.val+(-(H i.val d/H d d))*H d j.val =
      (Matrix.diagonal f*A*Matrix.diagonal f) i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,neg_mul,← sub_eq_add_neg]
    change H i.val j.val-H i.val d/H d d*H d j.val = f i*H i.val j.val*f j
    simp only [hH,f]
    have he : v d j.val = v j.val d := by unfold v; ring
    rw [he]
    field_simp [(hu d).ne',(hv i.val j.val).ne',(hv i.val d).ne',(hv j.val d).ne',(hv d d).ne']
    unfold v
    ring
  let U : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ := Matrix.fromBlocks 1 T 0 1
  have hU : U.det = 1 := by
    unfold U
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,mul_one]
  have hGram : realPolynomialMomentGram (leadingPolynomialMomentIndex d) L = Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j) <;> rfl
  have hMul : U*realPolynomialMomentGram (leadingPolynomialMomentIndex d) L = Matrix.fromBlocks (F*A*F) 0 C D := by
    unfold U
    rw [hGram,Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.zero_mul,zero_add,add_comm B,hCancel,hSchur]
  have h := congrArg Matrix.det hMul
  rw [Matrix.det_mul,hU,one_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_unique D] at h
  have hA : A.det ≠ 0 := determinant_realPolynomialMomentGram_ne_zero L
    (fun p hp ↦ bridgeVarianceLimitPolynomialMoment_mul_self_pos ha hp) d
  have hD : D default default = a^(2*d+2)/(4*(d:ℝ)+3) := by
    change H d d = _
    unfold H L
    rw [bridgeVarianceLimitPolynomialMoment_X_pow,show d+d+2 = 2*d+2 by omega]
    push_cast
    ring
  change ((realPolynomialMomentGram (leadingPolynomialMomentIndex d) L).det)/A.det = _
  rw [h,hD]
  unfold F
  rw [Matrix.det_diagonal]
  have hProd : (∏ i : Fin d, f i) =
      ∏ i : Fin d, (2*((d:ℝ)-(i.val:ℝ)))/(2*(d:ℝ)+2*(i.val:ℝ)+3) := by
    apply Finset.prod_congr rfl
    intro i _
    unfold f v
    rw [add_comm (2*(i.val:ℝ))]
  rw [hProd]
  field_simp [hA]

end NHBandPoisson
