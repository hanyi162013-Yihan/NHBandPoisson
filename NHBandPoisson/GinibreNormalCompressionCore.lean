module

public import NHBandPoisson.ComplexUnitaryMatrix
public import NHBandPoisson.GinibreDeterminantTraceBound
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Algebraic identities and norm estimates for the fixed-codimension
normal border of a compressed matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace NHBandPoisson

section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem norm_det_complex_submatrix_equiv (A : Matrix I I ℂ) (e f : J ≃ I) :
    ‖(A.submatrix e f).det‖ = ‖A.det‖ := by
  let p : Equiv.Perm I := e.symm.trans f
  have h : A.submatrix e f = (A.submatrix id p).submatrix e e := by
    ext i j
    simp [p,Matrix.submatrix_apply]
  rw [h,Matrix.det_submatrix_equiv_self,Matrix.det_permute',norm_mul]
  have hp : ‖((Equiv.Perm.sign p : ℤ) : ℂ)‖=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  rw [hp,one_mul]

theorem norm_det_complexUnitary_eq_one (U : ComplexUnitary I) : ‖U.val.det‖=1 := by
  have h : ‖U.val.det‖^2=1 := by
    have h := congrArg Complex.re (congrArg Matrix.det (complexUnitary_conjTranspose_mul U))
    rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one,mul_comm] at h
    change (U.val.det*conj U.val.det).re=1 at h
    rwa [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg U.val.det]

def ginibreUnitaryReindex (e : I ≃ J) : ComplexUnitary I ≃* ComplexUnitary J where
  toFun u := ⟨u.val.submatrix e.symm e.symm,Matrix.submatrix_equiv_mem_unitary.mpr u.property⟩
  invFun v := ⟨v.val.submatrix e e,Matrix.submatrix_equiv_mem_unitary.mpr v.property⟩
  left_inv u := by
    apply Subtype.ext
    ext i j
    simp
  right_inv v := by
    apply Subtype.ext
    ext i j
    simp
  map_mul' u v := by
    apply Subtype.ext
    simp

end

section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private theorem ginibreL2OperatorNorm_submatrix_equiv_le (A : Matrix I I ℂ) (e : K ≃ I) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  let p := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  have hx : Matrix.toEuclideanCLM (n:=K) (𝕜:=ℂ) (A.submatrix e e) x =
      p.symm (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A (p x)) := by
    dsimp only [p]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    apply (EuclideanSpace.equiv K ℂ).injective
    change A.submatrix e e *ᵥ x.ofLp = (A *ᵥ (x.ofLp ∘ e.symm)) ∘ e
    exact Matrix.submatrix_mulVec_equiv A x.ofLp e e
  rw [hx,p.symm.norm_map,← p.norm_map x,← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A).le_opNorm _

theorem ginibreL2OperatorNorm_submatrix_equiv (A : Matrix I I ℂ) (e : K ≃ I) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  refine le_antisymm (ginibreL2OperatorNorm_submatrix_equiv_le A e) ?_
  have h := ginibreL2OperatorNorm_submatrix_equiv_le (A.submatrix e e) e.symm
  simpa only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using h

omit [DecidableEq I] [DecidableEq K] in
theorem ginibreComplexFrobeniusSq_submatrix_equiv (A : Matrix I I ℂ) (e : K ≃ I) :
    ginibreComplexFrobeniusSq (A.submatrix e e) = ginibreComplexFrobeniusSq A := by
  unfold ginibreComplexFrobeniusSq
  calc
    _ = ∑ j : K, ∑ i : I, ‖A i (e j)‖^2 := Finset.sum_congr rfl fun j _ ↦
      Equiv.sum_comp e (fun i ↦ ‖A i (e j)‖^2)
    _ = _ := Equiv.sum_comp e (fun j ↦ ∑ i : I, ‖A i j‖^2)

omit [DecidableEq I] [DecidableEq K] in
theorem trace_ginibre_submatrix_equiv (A : Matrix I I ℂ) (e : K ≃ I) :
    (A.submatrix e e).trace=A.trace :=
  Equiv.sum_comp e (fun i ↦ A i i)

end

private theorem ginibreNormalTrace_fromBlocks {A B : Type*} [Fintype A] [Fintype B]
    (U : Matrix A A ℂ) (V : Matrix A B ℂ) (X : Matrix B A ℂ) (Y : Matrix B B ℂ) :
    (Matrix.fromBlocks U V X Y).trace = U.trace+Y.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]

variable {F J : Type*} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
local notation "I" => F ⊕ J
local notation "M" => Matrix I I ℂ
local notation "D" => Matrix I F ℂ

local notation "N" => Matrix (F ⊕ I) (F ⊕ I) ℂ
local notation "HS" => ginibreComplexFrobeniusSq

def ginibreNormalCoordinateEmbedding : D :=
  Matrix.fromRows (1 : Matrix F F ℂ) (0 : Matrix J F ℂ)

def ginibreNormalFrame (U : ComplexUnitary I) : D :=
  U.val*ginibreNormalCoordinateEmbedding

def ginibreNormalBorder (A : M) (W : D) : Matrix (F ⊕ I) (F ⊕ I) ℂ :=
  Matrix.fromBlocks (0 : Matrix F F ℂ) Wᴴ W A

private theorem norm_det_ginibreNormalCoordinateBorder (A : M) :
    ‖(ginibreNormalBorder A ginibreNormalCoordinateEmbedding).det‖ =
      ‖(A.submatrix Sum.inr Sum.inr).det‖ := by
  let e : Equiv.Perm (F ⊕ (F ⊕ J)) :=
    (Equiv.sumAssoc F F J).symm.trans (((Equiv.sumComm F F).sumCongr (Equiv.refl J)).trans
      (Equiv.sumAssoc F F J))
  let B := ginibreNormalBorder A ginibreNormalCoordinateEmbedding
  have h : B.submatrix id e =
      Matrix.fromBlocks (1 : Matrix F F ℂ) 0
        (Matrix.fromRows (A.submatrix Sum.inl Sum.inl) (A.submatrix Sum.inr Sum.inl))
        (Matrix.fromBlocks (1 : Matrix F F ℂ) (A.submatrix Sum.inl Sum.inr)
          0 (A.submatrix Sum.inr Sum.inr)) := by
    ext (i|i|i) (j|j|j)
    all_goals try rfl
    all_goals simp [B,e,ginibreNormalBorder,ginibreNormalCoordinateEmbedding,
      Matrix.fromRows,Matrix.conjTranspose_apply]
    · change (star ((1 : Matrix F F ℂ) j i)) = _
      rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_one]
    · rfl
  rw [← norm_det_complex_submatrix_equiv B (Equiv.refl _) e]
  change ‖(B.submatrix id e).det‖ = _
  rw [h,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,one_mul]

theorem norm_det_ginibreNormalBorder (A : M) (U : ComplexUnitary I) :
    ‖(ginibreNormalBorder A (ginibreNormalFrame U)).det‖ =
      ‖((U.valᴴ*A*U.val).submatrix Sum.inr Sum.inr).det‖ := by
  let P := ginibreNormalCoordinateEmbedding (F:=F) (J:=J)
  let W := ginibreNormalFrame U
  let D₀ : Matrix (F ⊕ I) (F ⊕ I) ℂ := Matrix.fromBlocks (1 : Matrix F F ℂ) 0 0 U.val
  have hW : U.valᴴ*W=P := by
    unfold W ginibreNormalFrame P
    rw [← Matrix.mul_assoc,complexUnitary_conjTranspose_mul U,Matrix.one_mul]
  have hW' : Wᴴ*U.val=Pᴴ := by
    rw [← hW,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h : D₀ᴴ*ginibreNormalBorder A W*D₀ =
      ginibreNormalBorder (U.valᴴ*A*U.val) P := by
    simp only [D₀,ginibreNormalBorder,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,hW,hW']
  have hD₀ : ‖D₀.det‖=1 := by
    simp only [D₀,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,norm_det_complexUnitary_eq_one U]
  calc
    _ = ‖(D₀ᴴ*ginibreNormalBorder A W*D₀).det‖ := by
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_mul,norm_star,hD₀,
        one_mul,mul_one]
    _ = _ := by rw [h,norm_det_ginibreNormalCoordinateBorder]

def ginibreNormalizedBorderMain (A E₀ : M) (W : D) (ω : ℂ) : N :=
  Matrix.fromBlocks (-(1 : Matrix F F ℂ)) Wᴴ (A⁻¹*W) (ω • (A⁻¹*E₀))

def ginibreNormalizedBorderReset (A Δ : M) (ω : ℂ) : N :=
  Matrix.fromBlocks (0 : Matrix F F ℂ) 0 0 (ω • (A⁻¹*Δ))

theorem ginibreNormalBorder_eq_factor (A E₀ Δ : M) (W : D) (ω : ℂ) (hA : IsUnit A.det) :
    ginibreNormalBorder (A + ω • (E₀+Δ)) W =
      Matrix.fromBlocks (1 : Matrix F F ℂ) 0 0 A *
        ((1 : N)+ginibreNormalizedBorderMain A E₀ W ω+ginibreNormalizedBorderReset A Δ ω) := by
  rw [ginibreNormalBorder,ginibreNormalizedBorderMain,ginibreNormalizedBorderReset]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,add_neg_cancel,smul_zero,add_assoc,
    Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,A.mul_nonsing_inv hA,smul_add]

theorem norm_det_ginibreNormalCompression_eq (A E₀ Δ : M) (U : ComplexUnitary I)
    (ω : ℂ) (hA : IsUnit A.det) :
    ‖((U.valᴴ*(A+ω • (E₀+Δ))*U.val).submatrix Sum.inr Sum.inr).det‖ =
      ‖A.det‖ * ‖((1 : N)+ginibreNormalizedBorderMain A E₀ (ginibreNormalFrame U) ω +
        ginibreNormalizedBorderReset A Δ ω).det‖ := by
  rw [← norm_det_ginibreNormalBorder,ginibreNormalBorder_eq_factor _ _ _ _ _ hA,
    Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,norm_mul]

theorem trace_ginibreNormalizedBorderMain (A E₀ : M) (W : D) (ω : ℂ) :
    (ginibreNormalizedBorderMain A E₀ W ω).trace =
      -(Fintype.card F:ℂ)+ω*(A⁻¹*E₀).trace := by
  simp only [ginibreNormalizedBorderMain,Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,
    Matrix.neg_apply,Matrix.one_apply_eq,Finset.sum_neg_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,mul_add,Finset.mul_sum]

theorem sq_norm_ginibreL2Operator_le_frobenius {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℂ) : ‖A‖^2 ≤ HS A := by
  have hA : ‖A‖ ≤ Real.sqrt (HS A) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _),
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct]
    unfold ginibreComplexFrobeniusSq
    rw [Finset.sum_comm (f:=fun (j i : K) ↦ ‖A i j‖^2),Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h : ‖∑ j : K, A i j * x j‖ ≤ ∑ j : K, ‖A i j‖*‖x j‖ := by
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun j : K ↦ A i j*x j)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans_eq
    (Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _))

theorem ginibreNormalFrame_adjoint_mul_self (U : ComplexUnitary I) :
    (ginibreNormalFrame U)ᴴ*ginibreNormalFrame U=1 := by
  let S := ginibreNormalCoordinateEmbedding (F:=F) (J:=J)
  change (U.val*S)ᴴ*(U.val*S)=1
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,
    complexUnitary_conjTranspose_mul U,Matrix.one_mul]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [ginibreNormalCoordinateEmbedding,S,Matrix.fromRows,Matrix.conjTranspose_apply]
  have h₁ : (∑ d : F, star ((1 : Matrix F F ℂ) d i)*(1 : Matrix F F ℂ) d j)=(1 : Matrix F F ℂ) i j := by
    have h : (1 : Matrix F F ℂ)ᴴ*1=(1 : Matrix F F ℂ) := by simp
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using
      congrArg (fun Z : Matrix F F ℂ ↦ Z i j) h
  change (∑ d : F, star ((1 : Matrix F F ℂ) d i)*(1 : Matrix F F ℂ) d j)+
    (∑ _d : J, star (0:ℂ)*0) = _
  simp only [h₁,mul_zero,Finset.sum_const_zero,add_zero]

private theorem trace_re_ginibreRectangular_mul_energy_le (A : M) (W : D) :
    (((A*W)ᴴ)*(A*W)).trace.re ≤ ‖A‖^2*(Wᴴ*W).trace.re := by
  have hRect (V : D) : (Vᴴ*V).trace.re=∑ j : F, ∑ i : I, ‖V i j‖^2 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
    simp only [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [hRect]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let x : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (W.col j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A x) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

theorem ginibreComplexFrobeniusSq_ginibreNormalizedBorderMain_le
    (A E₀ : M) (U : ComplexUnitary I) (ω : ℂ) :
    HS (ginibreNormalizedBorderMain A E₀ (ginibreNormalFrame U) ω) ≤
      (2+‖A⁻¹‖^2)*(Fintype.card F:ℝ)+‖ω‖^2*‖A⁻¹‖^2*HS E₀ := by
  let W := ginibreNormalFrame U
  let V := A⁻¹*W
  let B := ω • (A⁻¹*E₀)
  have hW : Wᴴ*W=1 := ginibreNormalFrame_adjoint_mul_self U
  have hV : (Vᴴ*V).trace.re ≤ ‖A⁻¹‖^2*(Fintype.card F:ℝ) := by
    simpa [V,hW] using trace_re_ginibreRectangular_mul_energy_le A⁻¹ W
  have hB : HS B ≤ ‖ω‖^2*‖A⁻¹‖^2*HS E₀ := by
    have h := mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_mul_le A⁻¹ E₀) (sq_nonneg ‖ω‖)
    simpa only [B,ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,
      ← Finset.mul_sum,mul_assoc] using h
  have hEq : HS (ginibreNormalizedBorderMain A E₀ W ω) =
      2*(Fintype.card F:ℝ)+(Vᴴ*V).trace.re+HS B := by
    change HS (Matrix.fromBlocks (-(1 : Matrix F F ℂ)) Wᴴ V B) = _
    rw [ginibreComplexFrobeniusSq_eq_trace_re,Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply,ginibreNormalTrace_fromBlocks]
    rw [ginibreComplexFrobeniusSq_eq_trace_re (A:=B)]
    simp only [Matrix.conjTranspose_neg,Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,
      Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.one_mul,Matrix.trace_add,Complex.add_re]
    rw [Matrix.trace_mul_comm W Wᴴ,hW]
    simp
    ring
  rw [hEq]
  nlinarith only [hV,hB]

theorem rank_ginibreNormalizedBorderReset_le (A Δ : M) (ω : ℂ) :
    (ginibreNormalizedBorderReset (F:=F) (J:=J) A Δ ω).rank ≤ Δ.rank := by
  let P := Matrix.fromCols (0 : Matrix I F ℂ) (1 : Matrix I I ℂ)
  let Y := ω • (A⁻¹*Δ)
  have hB : ginibreNormalizedBorderReset (F:=F) (J:=J) A Δ ω = Pᴴ*Y*P := by
    rw [show Pᴴ*Y = Matrix.fromRows (0 : Matrix F I ℂ) Y by
      simp only [P,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul,
        Matrix.conjTranspose_zero,Matrix.conjTranspose_one,Matrix.zero_mul,Matrix.one_mul]]
    dsimp only [P]
    rw [Matrix.fromRows_mul_fromCols]
    simp [ginibreNormalizedBorderReset,Y]
  rw [hB]
  have hY : Y=(ω • A⁻¹)*Δ := by rw [Matrix.smul_mul]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (hY ▸ Matrix.rank_mul_le_right (ω • A⁻¹) Δ))

theorem sq_norm_ginibreNormalizedBorderReset_le (A Δ : M) (ω : ℂ) :
    ‖ginibreNormalizedBorderReset (F:=F) (J:=J) A Δ ω‖^2 ≤ ‖ω‖^2*‖A⁻¹‖^2*HS Δ := by
  let B := ginibreNormalizedBorderReset (F:=F) (J:=J) A Δ ω
  have hEq : HS B = ‖ω‖^2*HS (A⁻¹*Δ) := by
    simp only [B,ginibreNormalizedBorderReset,ginibreComplexFrobeniusSq,
      Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add,add_zero,
      Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,← mul_add]
  refine (sq_norm_ginibreL2Operator_le_frobenius B).trans ?_
  rw [hEq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_mul_le _ _) (sq_nonneg _)

end NHBandPoisson
