module

public import NHBandPoisson.GinibreFramePinnedTangentHessian
public import NHBandPoisson.GinibreCycleFourierUnitary

/-! The pinned principal minor is the nonconstant Fourier determinant
divided by the number of sites. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

def ginibreTangentFourierDeterminant (n : ℕ) (q : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, (1-cycleAveragingFourierValue (n+1) (j+1))*
    (1+(1-2*q)*cycleAveragingFourierValue (n+1) (j+1))

theorem map_ginibreCycleAveragingMatrix (n : ℕ) :
    Complex.ofRealHom.mapMatrix (ginibreCycleAveragingMatrix n) = ginibreCycleAveragingComplex n := by
  let f := Complex.ofRealHom
  change f.mapMatrix (ginibreCycleAveragingMatrix n)=_
  unfold ginibreCycleAveragingMatrix ginibreCyclicShiftMatrix ginibreCycleAveragingComplex
    ginibreForwardShiftComplex
  simp only [Matrix.transpose_permMatrix,show ((finRotate n).symm)⁻¹=finRotate n from rfl]
  ext i j
  simp [f,Matrix.one_apply,add_comm,add_left_comm,add_assoc]
  split_ifs <;> norm_num

private theorem map_ginibreAngularHessianMatrix (n : ℕ) (q : ℝ) :
    Complex.ofRealHom.mapMatrix (ginibreAngularHessianMatrix n q) =
      ginibreAngularHessianComplex n q := by
  let f := Complex.ofRealHom
  have hP : f.mapMatrix (ginibreCycleAveragingMatrix n) = ginibreCycleAveragingComplex n :=
    map_ginibreCycleAveragingMatrix n
  change f.mapMatrix ((1-ginibreCycleAveragingMatrix n)*(1+(1-2*q) • ginibreCycleAveragingMatrix n))=_
  rw [map_mul,map_sub,map_one,hP,map_add,map_one]
  congr 1
  have h (R : Matrix (Fin n) (Fin n) ℝ) :
      f.mapMatrix ((1-2*q) • R)=((1-2*q:ℝ):ℂ) • f.mapMatrix R := by
    ext i j
    exact Complex.ofReal_mul _ _
  rw [h,hP]

private theorem adjugate_unitary_conjugate {I : Type*} [Fintype I] [DecidableEq I]
    (u : ComplexUnitary I) (B : Matrix I I ℂ) :
    (u.val*B*u.valᴴ).adjugate=u.val*B.adjugate*u.valᴴ := by
  let U := u.val
  have hL : Uᴴ*U=1 := complexUnitary_conjTranspose_mul u
  have hR : U*Uᴴ=1 := complexUnitary_mul_conjTranspose u
  have hU : U.adjugate=U.det • Uᴴ := by
    calc
      _ = Uᴴ*(U*U.adjugate) := by rw [← Matrix.mul_assoc,hL,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  have hV : (Uᴴ).adjugate=(Uᴴ).det • U := by
    calc
      _ = U*(Uᴴ*(Uᴴ).adjugate) := by rw [← Matrix.mul_assoc,hR,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  have hDet : U.det*(Uᴴ).det=1 := by rw [← Matrix.det_mul,hR,Matrix.det_one]
  change (U*B*Uᴴ).adjugate=_
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,hU,hV,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hDet,one_smul,Matrix.mul_assoc]

theorem det_ginibrePinnedTangentHessian (n : ℕ) (q : ℝ) :
    (ginibrePinnedTangentHessian n q).det =
      ginibreTangentFourierDeterminant n q/(n+1:ℝ) := by
  let I := Fin (n+1)
  let M := Matrix I I ℂ
  let V := ginibreAngularHessianComplex (n+1) q
  let F := ginibreCycleFourierMatrix (n+1) (ginibreCycleRoot (n+1))
  let u := ginibreUnitaryCycleFourier n
  let U := u.val
  let s := (Real.sqrt ((n+1:ℕ):ℝ))⁻¹
  let d (j : I) : ℂ :=
    (((1-cycleAveragingFourierValue (n+1) j)*(1+(1-2*q)*cycleAveragingFourierValue (n+1) j):ℝ):ℂ)
  let D := Matrix.diagonal d
  have hd₀ : d 0=0 := by norm_num [d,cycleAveragingFourierValue]
  have hD : F⁻¹*V*F=D := ginibreAngularHessianComplex_fourierValue n q
  have hF : IsUnit F.det := isUnit_det_ginibreCycleFourierMatrix
    (isPrimitiveRoot_ginibreCycleRoot (Nat.succ_ne_zero n))
  have hUV : V*U=U*D := by
    have h := congrArg (fun A : M ↦ F*A) hD
    change F*(F⁻¹*V*F)=F*D at h
    rw [← Matrix.mul_assoc F _ F,← Matrix.mul_assoc F F⁻¹ V,Matrix.mul_nonsing_inv _ hF,
      Matrix.one_mul] at h
    change V*((s:ℂ) • F)=((s:ℂ) • F)*D
    rw [Matrix.mul_smul,Matrix.smul_mul,h]
  have hV : U*D*Uᴴ=V := by
    rw [← hUV,Matrix.mul_assoc,complexUnitary_mul_conjTranspose u,Matrix.mul_one]
  have hAdj : V.adjugate=U*D.adjugate*Uᴴ := hV ▸ adjugate_unitary_conjugate u D
  let a (i : I) := ∏ j ∈ Finset.univ.erase i, d j
  have ha (i : I) (hi : i≠0) : a i=0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ _⟩) hd₀
  have hAdj₀ : V.adjugate 0 0=(s:ℂ)*(s:ℂ)*a 0 := by
    rw [hAdj,Matrix.adjugate_diagonal,Matrix.mul_apply]
    change (∑ i, (U*Matrix.diagonal a) 0 i*Uᴴ i 0)=_
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single 0]
    · have hU₀ : U 0 0=(s:ℂ) := ginibreUnitaryCycleFourier_first_col n 0
      rw [hU₀,Complex.star_def,Complex.conj_ofReal]
      ring
    · intro i _ hi
      rw [ha i hi,mul_zero,zero_mul]
    · simp
  have ha₀ : a 0=(ginibreTangentFourierDeterminant n q:ℂ) := by
    have he : (∏ j ∈ Finset.univ.erase (0:I), d j)=∏ j : Fin n, d j.succ := by
      apply Finset.prod_bij (fun i hi ↦ (i.pred (Finset.ne_of_mem_erase hi)))
      · simp
      · intro i hi j hj hij
        simpa only [Fin.succ_pred] using congrArg Fin.succ hij
      · intro j _
        exact ⟨j.succ,Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _,Finset.mem_univ _⟩,Fin.pred_succ _⟩
      · intro i hi
        rw [Fin.succ_pred]
    unfold a
    rw [he,ginibreTangentFourierDeterminant,Complex.ofReal_prod]
    exact (Fin.prod_univ_eq_prod_range (fun j : ℕ ↦
      (((1-cycleAveragingFourierValue (n+1) (j+1))*(1+(1-2*q)*
        cycleAveragingFourierValue (n+1) (j+1)):ℝ):ℂ)) n)
  have hMinor : V.adjugate 0 0=(V.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp
  have hMap : Complex.ofRealHom.mapMatrix (ginibrePinnedTangentHessian n q) =
      V.submatrix Fin.succ Fin.succ := by
    unfold ginibrePinnedTangentHessian
    change (Complex.ofRealHom.mapMatrix (ginibreAngularHessianMatrix _ _)).submatrix _ _=_
    rw [map_ginibreAngularHessianMatrix]
  have h := Complex.ofRealHom.map_det (ginibrePinnedTangentHessian n q)
  rw [hMap,← hMinor,hAdj₀,ha₀] at h
  have hs : s*s=(n+1:ℝ)⁻¹ := by
    unfold s
    rw [← pow_two,inv_pow,Real.sq_sqrt (by positivity),Nat.cast_add,Nat.cast_one]
  apply Complex.ofReal_injective
  rw [show ((ginibrePinnedTangentHessian n q).det:ℂ)=_ from h,← Complex.ofReal_mul,hs,
    ← Complex.ofReal_mul,div_eq_mul_inv,mul_comm]

end NHBandPoisson
