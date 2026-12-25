module

public import NHBandPoisson.KernelProjectedGram
public import NHBandPoisson.KernelOmittedDirection

/-! Exact row cofactor expansion when the input chart is anchored in the
last block and the output hyperplane is projected. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem kernelProjectedGram_mul_right_unitary (R U : BandMatrix W ℓ) (hU : U * Uᴴ = 1)
    (b : Fin ℓ) (o : Fin W → ℂ) :
    kernelProjectedGram (R * U) b o = kernelProjectedGram R b o := by
  have h : (R * U) * (R * U)ᴴ = R * Rᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc R, ← Matrix.mul_assoc U Uᴴ,
      hU,Matrix.one_mul]
  unfold kernelProjectedGram
  simp only [h]

/-- The signed cofactor with the input column fixed and the deleted
output row indexed within the last block. -/
noncomputable def kernelAnchoredRowCofactor (R : BandMatrix W ℓ) (i : Site W ℓ)
    (d : Fin W) : ℂ := R.adjugate i (i.1,d)

/-- At a kernel vector with a nonzero anchor, the projected Gram form
is the squared row-cofactor contraction times the projective length
factor. The proof is valid for singular tangent matrices. -/
theorem kernelProjectedGram_eq_anchoredRowCofactors (R : BandMatrix W ℓ)
    (v : BandVector W ℓ) (hv : R *ᵥ v = 0) (i : Site W ℓ) (hi : v i ≠ 0)
    (o : Fin W → ℂ) (ho : directionLengthSq o = 1) :
    kernelProjectedGram R i.1 o =
      (directionLengthSq v / ‖v i‖^2) * ‖∑ d, kernelAnchoredRowCofactor R i d * o d‖^2 := by
  obtain ⟨U,hU,hCol⟩ := exists_diagonalBlockUnitary_col i o ho
  let D := diagonalBlockMatrix U
  let P := Dᴴ * R
  let C := P.submatrix (Subtype.val : DeletedSite i → Site W ℓ) id
  let e : Fin W → ℂ := Pi.single i.2 1
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hD' : Dᴴ * D = 1 := mul_eq_one_comm.mp hD
  have hO : U i.1 *ᵥ e = o := by
    unfold e
    rw [Matrix.mulVec_single]
    funext j
    have h := hCol (i.1,j)
    rw [Matrix.col_apply] at h
    simpa [diagonalBlockMatrix,Matrix.col_apply] using h
  have hProj : kernelProjectedGram R i.1 o = kernelProjectedGram P i.1 e := by
    have h := kernelProjectedGram_conjugation P U hU i.1 e
    change kernelProjectedGram (D * P * Dᴴ) i.1 (U i.1 *ᵥ e) = _ at h
    have he : D * P * Dᴴ = R * Dᴴ := by unfold P; rw [← Matrix.mul_assoc,hD,Matrix.one_mul]
    rw [he,hO,kernelProjectedGram_mul_right_unitary R Dᴴ
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hD')] at h
    exact h
  let w := (v i)⁻¹ • v
  have hw : w i = 1 := by change (v i)⁻¹ * v i = 1; exact inv_mul_cancel₀ hi
  have hP : P *ᵥ v = 0 := by unfold P; rw [← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  have hC : C *ᵥ w = 0 := by
    unfold w
    rw [Matrix.mulVec_smul]
    have h : C *ᵥ v = 0 := funext fun r ↦ congrFun hP r.val
    rw [h,smul_zero]
  have hGram := congrArg Complex.re (det_gram_eq_pinnedMinor C w hw hC)
  change (C * Cᴴ).det.re = ‖(principalMinor P i).det‖^2 * directionLengthSq w at hGram
  have hN : directionLengthSq w = directionLengthSq v / ‖v i‖^2 := by
    unfold w
    rw [directionLengthSq_smul,norm_inv,inv_pow,div_eq_mul_inv,mul_comm]
  have hAdj : Dᴴ.adjugate = Dᴴ.det • D := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      unitary_adjugate_eq_det_smul_conjTranspose Dᴴ
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hD')
  have hDnorm : ‖Dᴴ.det‖ = 1 := norm_det_eq_one_of_mul_conjTranspose Dᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hD')
  have hSum : (R.adjugate * D) i i = ∑ d, kernelAnchoredRowCofactor R i d * o d := by
    unfold kernelAnchoredRowCofactor
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have he (b : Fin ℓ) : (∑ d : Fin W, R.adjugate i (b,d) * D (b,d) i) =
        if b = i.1 then (∑ d, R.adjugate i (i.1,d) * o d) else 0 := by
      by_cases hb : b = i.1
      · subst b
        rw [ite_eq_left rfl]
        apply Finset.sum_congr rfl
        intro d _
        have hd := hCol (i.1,d)
        rw [Matrix.col_apply, ite_eq_left rfl] at hd
        change D (i.1,d) i = o d at hd
        rw [hd]
      · rw [ite_eq_right hb]
        apply Finset.sum_eq_zero
        intro d _
        have hd := hCol (b,d)
        rw [Matrix.col_apply] at hd
        have hd' : D (b,d) i = 0 := by simpa only [hb,ite_false] using hd
        rw [hd',mul_zero]
    simp_rw [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hDet : ‖(principalMinor P i).det‖ = ‖∑ d, kernelAnchoredRowCofactor R i d * o d‖ := by
    rw [← adjugate_diag_eq_principalMinor_det]
    unfold P
    rw [Matrix.adjugate_mul_distrib,hAdj,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,
      norm_mul,hDnorm,one_mul,hSum]
  rw [hProj, kernelProjectedGram_basis]
  change (C * Cᴴ).det.re = _
  rw [hGram,hDet,hN,mul_comm]

end NHBandPoisson
