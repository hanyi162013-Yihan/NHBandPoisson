module

public import NHBandPoisson.GinibreCyclicRowQuadratic
public import NHBandPoisson.GinibreFrameTangentNormalization

/-! The densities of the additive constraint and the unrestricted row
recover the scalar tangent normalization exactly. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal

namespace NHBandPoisson

theorem det_ginibreCyclicComplexRowPrecision (n : ℕ) (q : ℝ) :
    (ginibreCyclicComplexRowPrecision n q).det=
      (((2*(1-q)/3)*(ginibreTangentFourierDeterminant n q/(n+1:ℝ)^2):ℝ):ℂ) := by
  let u := ginibreUnitaryCycleFourier n
  let U := u.val
  let d (i : Fin (n+1)) := (1+(1-2*q)*cycleAveragingFourierValue (n+1) i)/3
  let H := ginibreCyclicComplexRowPrecision n q
  have h := congrArg Matrix.det (ginibreCyclicComplexRowPrecision_fourier n q)
  change (Uᴴ*H*U).det=(Matrix.diagonal (fun i ↦ (d i:ℂ))).det at h
  have hU : Uᴴ.det*U.det=1 := by
    rw [← Matrix.det_mul,complexUnitary_conjTranspose_mul u,Matrix.det_one]
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,hU,one_mul,Matrix.det_diagonal,
    ← Complex.ofReal_prod] at h
  rw [h,Fin.prod_univ_succ]
  congr 1
  have hd₀ : d 0=2*(1-q)/3 := by
    unfold d cycleAveragingFourierValue
    simp
    ring
  have hProduct : (∏ i : Fin n, d i.succ)=ginibreTangentFourierDeterminant n q/(n+1:ℝ)^2 := by
    unfold ginibreTangentFourierDeterminant
    rw [Finset.prod_mul_distrib,prod_one_sub_cycleAveragingFourierValue]
    change (∏ i : Fin n, (1+(1-2*q)*cycleAveragingFourierValue (n+1) ((i:ℕ)+1))/3)=_
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (1+(1-2*q)*cycleAveragingFourierValue (n+1) (j+1))/3)]
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range]
    push_cast
    have hL : (n+1:ℝ)≠0 := by positivity
    field_simp
  rw [hd₀,hProduct]

private theorem ginibreCyclicComplexRowPrecision_mulVec_const (n : ℕ) (q : ℝ) :
    ginibreCyclicComplexRowPrecision n q *ᵥ (fun _ ↦ (1:ℂ)) =
      ((2*(1-q)/3:ℝ):ℂ) • (fun _ : Fin (n+1) ↦ (1:ℂ)) := by
  funext i
  unfold ginibreCyclicComplexRowPrecision
  have he := RingHom.map_mulVec Complex.ofRealHom (flatScorePrecision q (n+1)) (fun _ ↦ (1:ℝ)) i
  have hOne : ((Complex.ofRealHom : ℝ → ℂ) ∘ (fun _ : Fin (n+1) ↦ (1:ℝ)))=fun _ ↦ 1 := by
    funext j
    exact map_one Complex.ofRealHom
  rw [flatScorePrecision_mulVec,flatScoreLinear_apply,hOne] at he
  have hReal (r : ℝ) : Complex.ofRealHom r=(r:ℂ) := rfl
  simpa only [sub_self,add_zero,mul_zero,mul_one,Pi.smul_apply,smul_eq_mul,
    RingHom.mapMatrix_apply,hReal] using he.symm

theorem sum_entries_ginibreCyclicComplexRowCovariance {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    (∑ i, ∑ j, ginibreCyclicComplexRowCovariance n q W i j) =
      (((n+1:ℝ)/(W*(2*(1-q)/3))):ℝ) := by
  let H := ginibreCyclicComplexRowPrecision n q
  let K := ginibreCyclicComplexRowCovariance n q W
  let b := 2*(1-q)/3
  let z : Fin (n+1) → ℂ := fun _ ↦ 1
  have hb : 0<b := by unfold b; linarith
  have hH : H*ᵥ z=(b:ℂ) • z := ginibreCyclicComplexRowPrecision_mulVec_const n q
  have hi : K⁻¹=(W:ℂ) • H := inv_ginibreCyclicComplexRowCovariance hq hδ hδ' hBulk hW n
  have hK : K.PosDef := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have he : K⁻¹ *ᵥ ((((W*b)⁻¹:ℝ):ℂ) • z)=z := by
    rw [hi,Matrix.smul_mulVec,Matrix.mulVec_smul,hH,smul_smul,smul_smul]
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
    have h : W*(W*b)⁻¹*b=1 := by field_simp
    rw [h,Complex.ofReal_one,one_smul]
  have hz : K *ᵥ z=(((W*b)⁻¹:ℝ):ℂ) • z := by
    calc
      _ = K *ᵥ (K⁻¹ *ᵥ ((((W*b)⁻¹:ℝ):ℂ) • z)) := congrArg (K *ᵥ ·) he.symm
      _ = _ := by rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit),Matrix.one_mulVec]
  change (∑ i, ∑ j, K i j)=_
  have h (i : Fin (n+1)) : (∑ j, K i j)=(((W*b)⁻¹:ℝ):ℂ) := by
    simpa only [z,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_one] using congrFun hz i
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Complex.ofReal_natCast]
  rw [← Complex.ofReal_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]

theorem det_to_sum_entries_ginibreCyclicComplexRowCovariance {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    let K := ginibreCyclicComplexRowCovariance n q W
    K.det.re/(∑ i, ∑ j, K i j).re =
      W⁻¹^n*((n+1:ℝ)/ginibreTangentFourierDeterminant n q) := by
  intro K
  have hb : 0<2*(1-q)/3 := by linarith
  have hN : 0<(n+1:ℝ) := by positivity
  have hD := ginibreTangentFourierDeterminant_pos hq hδ hδ' hBulk n
  change K.det.re/(∑ i, ∑ j, ginibreCyclicComplexRowCovariance n q W i j).re=_
  rw [sum_entries_ginibreCyclicComplexRowCovariance hq hδ hδ' hBulk hW,Complex.ofReal_re]
  unfold K ginibreCyclicComplexRowCovariance
  rw [Matrix.det_smul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,det_ginibreCyclicComplexRowPrecision,
    Fintype.card_fin,← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,pow_succ]
  field_simp [show 1-q≠0 by linarith]

end NHBandPoisson
