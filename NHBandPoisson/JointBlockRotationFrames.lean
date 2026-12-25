module

public import NHBandPoisson.UnitaryDirection
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Choose two unitary bases for a pair of directions so the relative
change of basis is the prescribed two-coordinate block. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem exists_unitary_two_columns (i j : I) (hij : i≠j)
    (v u : EuclideanSpace ℂ I) (hv : ‖v‖=1) (hu : ‖u‖=1) (hvu : ⟪v,u⟫_ℂ=0) :
    ∃ U : Matrix I I ℂ, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      (∀ k, U k i=v k) ∧ (∀ k, U k j=u k) := by
  let E := EuclideanSpace ℂ I
  let w (k : I) : E := if k=i then v else u
  let s : Set I := {i,j}
  have huv : ⟪u,v⟫_ℂ=0 := by
    rw [← inner_conj_symm]
    simpa only [hvu,map_zero]
  have hO : Orthonormal ℂ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.val=i ∨ a.val=j := by
      have h : a.val∈({i,j}:Set I) := a.property
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h
    have hb : b.val=i ∨ b.val=j := by
      have h : b.val∈({i,j}:Set I) := b.property
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have h : a=b := Subtype.ext (ha.trans hb.symm)
      simp [Set.domRestrict,w,ha,hb,h,inner_self_eq_norm_sq_to_K,hv]
    · have h : a≠b := fun h ↦ hij (ha.symm.trans ((congrArg Subtype.val h).trans hb))
      simp [Set.domRestrict,w,ha,hb,h,hvu,Ne.symm hij]
    · have h : a≠b := fun h ↦ hij (hb.symm.trans ((congrArg Subtype.val h).symm.trans ha))
      simp [Set.domRestrict,w,ha,hb,h,huv,Ne.symm hij]
    · have h : a=b := Subtype.ext (ha.trans hb.symm)
      simp [Set.domRestrict,w,ha,hb,h,inner_self_eq_norm_sq_to_K,hu,Ne.symm hij]
  obtain ⟨B,hB⟩ := hO.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜:=ℂ) (ι:=I))
  let e := EuclideanSpace.basisFun I ℂ
  let U := e.toBasis.toMatrix B
  refine ⟨U,e.toMatrix_orthonormalBasis_conjTranspose_mul_self B,
    e.toMatrix_orthonormalBasis_self_mul_conjTranspose B,?_,?_⟩
  · intro k
    change e.toBasis.repr (B i) k=v k
    rw [hB i (by simp [s]),show w i=v by simp [w]]
    rfl
  · intro k
    change e.toBasis.repr (B j) k=u k
    rw [hB j (by simp [s]),show w j=u by simp [w,Ne.symm hij]]
    rfl

noncomputable def jointAngleCore (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r : ℂ := (Real.sqrt (1-‖w‖^2):ℝ)
  Matrix.of fun i j ↦ if i=0 then if j=0 then w else r else if j=0 then r else -conj w

theorem jointAngleCore_conjTranspose_mul (w : ℂ) (hw : ‖w‖≤1) :
    (jointAngleCore w)ᴴ*jointAngleCore w=1 := by
  let r := Real.sqrt (1-‖w‖^2)
  have hx : 0≤1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hr : (r:ℂ)*(r:ℂ)=1-(‖w‖:ℂ)^2 := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt hx]
    push_cast
    rfl
  have hW : w*conj w=(‖w‖:ℂ)^2 := Complex.mul_conj' w
  have hW' : conj w*w=(‖w‖:ℂ)^2 := (mul_comm _ _).trans hW
  have hf (i : Fin 2) : i=0 ∨ i=1 := by fin_cases i <;> decide
  ext i j
  rcases hf i with rfl | rfl <;> rcases hf j with rfl | rfl <;>
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,jointAngleCore,Matrix.of_apply,
      Complex.star_def,Complex.conj_ofReal,Complex.conj_conj,map_neg,Matrix.one_apply_eq,
      Matrix.one_apply_ne,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,if_true,if_false]
  · rw [hW',hr]
    ring
  · rw [Matrix.one_apply_ne (show (0:Fin 2)≠1 by decide)]
    ring
  · rw [Matrix.one_apply_ne (show (1:Fin 2)≠0 by decide)]
    ring
  · rw [neg_mul_neg,hW,hr]
    ring

def jointAngleBlockIndex (W : ℕ) : Fin 2 ⊕ Fin W ≃ Fin (W+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 W))

noncomputable def jointAngleBlock (W : ℕ) (w : ℂ) : Matrix (Fin (W+2)) (Fin (W+2)) ℂ :=
  (Matrix.fromBlocks (jointAngleCore w) 0 0 (1:Matrix (Fin W) (Fin W) ℂ)).submatrix
    (jointAngleBlockIndex W).symm (jointAngleBlockIndex W).symm

theorem jointAngleBlock_conjTranspose_mul (W : ℕ) (w : ℂ) (hw : ‖w‖≤1) :
    (jointAngleBlock W w)ᴴ*jointAngleBlock W w=1 := by
  let e := (jointAngleBlockIndex W).symm
  unfold jointAngleBlock
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    zero_add,Matrix.one_mul,jointAngleCore_conjTranspose_mul w hw,Matrix.fromBlocks_one,
    Matrix.submatrix_one_equiv]

theorem jointAngleBlock_mulVec_first (W : ℕ) (w : ℂ) :
    jointAngleBlock W w*ᵥ(Pi.single (0:Fin (W+2)) 1)=
      w • Pi.single (0:Fin (W+2)) 1+
        (Real.sqrt (1-‖w‖^2):ℂ) • Pi.single (1:Fin (W+2)) 1 := by
  let e := jointAngleBlockIndex W
  have h₀ : e (.inl 0)=0 := Fin.ext rfl
  have h₁ : e (.inl 1)=1 := Fin.ext rfl
  rw [Matrix.mulVec_single_one]
  funext p
  obtain ⟨i,rfl⟩ := e.surjective p
  change (Matrix.fromBlocks (jointAngleCore w) 0 0 (1:Matrix (Fin W) (Fin W) ℂ))
      (e.symm (e i)) (e.symm 0)=_
  rw [← h₀,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rcases i with i | i
  · have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · simp [jointAngleCore,h₀,h₁,show (0:Fin (W+2))≠1 by intro h; have he := congrArg Fin.val h; simp at he]
    · simp [jointAngleCore,h₀,h₁,show (1:Fin (W+2))≠0 by intro h; have he := congrArg Fin.val h; simp at he]
  · have h₀' : e (.inr i)≠0 := fun h ↦ Sum.inr_ne_inl (e.injective (h.trans h₀.symm))
    have h₁' : e (.inr i)≠1 := fun h ↦ Sum.inr_ne_inl (e.injective (h.trans h₁.symm))
    simp [Pi.single_eq_of_ne h₀',Pi.single_eq_of_ne h₁',h₀,h₁]

set_option maxHeartbeats 1800000 in
theorem exists_jointAngleFrames (W : ℕ) (L R : EuclideanSpace ℂ (Fin (W+2)))
    (hL : ‖L‖=1) (hR : ‖R‖=1) (hw : ‖⟪L,R⟫_ℂ‖<1) :
    ∃ V U : Matrix (Fin (W+2)) (Fin (W+2)) ℂ,
      Vᴴ*V=1 ∧ V*Vᴴ=1 ∧ Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
        (∀ j,V j 0=L j) ∧ (∀ j,U j 0=R j) ∧ Vᴴ*U=jointAngleBlock W ⟪L,R⟫_ℂ := by
  let w := ⟪L,R⟫_ℂ
  let ρ := Real.sqrt (1-‖w‖^2)
  let q := ((ρ:ℂ)⁻¹) • (R-w • L)
  have hrad : 0<1-‖w‖^2 := by change ‖w‖<1 at hw; nlinarith [norm_nonneg w]
  have hρ : 0<ρ := Real.sqrt_pos.mpr hrad
  have hρC : (ρ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hwM : w*conj w=(‖w‖:ℂ)^2 := Complex.mul_conj' w
  have hLL : ⟪L,L⟫_ℂ=1 := by simp [inner_self_eq_norm_sq_to_K,hL]
  have hOrth : ⟪L,q⟫_ℂ=0 := by
    unfold q
    rw [inner_smul_right,inner_sub_right,inner_smul_right,hLL,mul_one,sub_self,mul_zero]
  have hNorm : ‖R-w • L‖^2=ρ^2 := by
    have hρsq : ρ^2=1-‖w‖^2 := Real.sq_sqrt hrad.le
    have hi : ⟪R,L⟫_ℂ=conj w := (inner_conj_symm R L).symm
    rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,hi,hwM,norm_smul,hL,hR,mul_one,
      ← Complex.ofReal_pow,hρsq]
    change 1^2-2*((‖w‖^2:ℝ):ℂ).re+‖w‖^2=1-‖w‖^2
    rw [Complex.ofReal_re]
    ring
  have hq : ‖q‖=1 := by
    unfold q
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,
      show ‖R-w • L‖=ρ by
        have h := congrArg Real.sqrt hNorm
        rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq hρ.le] at h,
      inv_mul_cancel₀ hρ.ne']
  obtain ⟨V,hV,hV',hVL,hVq⟩ := exists_unitary_two_columns (0:Fin (W+2)) 1 (by intro h; have he := congrArg Fin.val h; simp at he) L q hL hq hOrth
  let C := jointAngleBlock W w
  let U := V*C
  have hC : Cᴴ*C=1 := jointAngleBlock_conjTranspose_mul W w hw.le
  have hU : Uᴴ*U=1 := by
    unfold U
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hV,Matrix.one_mul,hC]
  have hU' : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  have hVUR : Vᴴ*U=C := by
    change Vᴴ*(V*C)=C
    rw [← Matrix.mul_assoc,hV,Matrix.one_mul]
  have hqR : (ρ:ℂ) • q=R-w • L := by
    unfold q
    rw [smul_smul,mul_inv_cancel₀ hρC,one_smul]
  refine ⟨V,U,hV,hV',hU,hU',hVL,?_,hVUR⟩
  intro j
  have hCol : U*ᵥ(Pi.single (0:Fin (W+2)) 1)=
      w • (V.col 0)+(ρ:ℂ) • (V.col 1) := by
    change (V*C)*ᵥ(Pi.single 0 1)=_
    rw [← Matrix.mulVec_mulVec,show C=jointAngleBlock W w from rfl,jointAngleBlock_mulVec_first,
      Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  rw [Matrix.mulVec_single_one] at hCol
  have hAt := congrFun hCol j
  simp only [Matrix.col,Matrix.transpose_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hVL,hVq] at hAt
  change U j 0=w*L j+(ρ:ℂ)*q j at hAt
  rw [hAt]
  have h := congrFun (congrArg WithLp.ofLp hqR) j
  change (ρ:ℂ)*q j=R j-w*L j at h
  rw [h]
  ring

end NHBandPoisson
