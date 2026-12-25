module

public import NHBandPoisson.JointConstraintGram
public import NHBandPoisson.JointChartVolume
public import NHBandPoisson.CofactorDeletion
public import NHBandPoisson.UnitaryDirection

/-! Removing the one redundant left equation changes the constraint
volume by exactly the squared pin coordinate of its redundancy vector. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

abbrev JointFullActionIndex (n : ℕ) := Fin (n+1) ⊕ Fin (n+1)

def jointFullConstraintMatrix (S : Fin (n+1) → Fin (n+1) → Prop)
    (l r : Fin (n+1) → ℂ) : Matrix (JointFullActionIndex n) (JointSupportedEntry S) ℂ :=
  Matrix.of fun i p ↦ i.elim (fun a ↦ if p.val.1=a then r p.val.2 else 0)
    (fun b ↦ if p.val.2=b then l p.val.1 else 0)

def jointFullConstraintNormal (l r : Fin (n+1) → ℂ) : JointFullActionIndex n → ℂ :=
  Sum.elim (fun i ↦ conj (l i)) (fun j ↦ -conj (r j))

noncomputable def jointFullConstraintGram (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) : Matrix (JointFullActionIndex n) (JointFullActionIndex n) ℂ :=
  jointFullConstraintMatrix S l r*(jointFullConstraintMatrix S l r)ᴴ

theorem star_jointFullConstraintMatrix_mulVec_normal (S : Fin (n+1) → Fin (n+1) → Prop)
    (l r : Fin (n+1) → ℂ) :
    (jointFullConstraintMatrix S l r)ᴴ*ᵥjointFullConstraintNormal l r=0 := by
  funext p
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.conjTranspose_apply,
    jointFullConstraintMatrix,jointFullConstraintNormal,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    apply_ite,Complex.star_def,map_zero,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Pi.zero_apply]
  ring

theorem jointFullConstraintGram_mulVec_normal (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) :
    jointFullConstraintGram S l r*ᵥjointFullConstraintNormal l r=0 := by
  unfold jointFullConstraintGram
  rw [← Matrix.mulVec_mulVec,star_jointFullConstraintMatrix_mulVec_normal,Matrix.mulVec_zero]

def jointTrimmedConstraintIndex (n : ℕ) : Fin (n+1) ⊕ Fin n → JointFullActionIndex n :=
  Sum.map id Fin.castSucc

def jointTrimmedConstraintMatrix (S : Fin (n+1) → Fin (n+1) → Prop)
    (l r : Fin (n+1) → ℂ) : Matrix (Fin (n+1) ⊕ Fin n) (JointSupportedEntry S) ℂ :=
  (jointFullConstraintMatrix S l r).submatrix (jointTrimmedConstraintIndex n) id

def jointTrimmedConstraintIndexEquiv (n : ℕ) :
    (Fin (n+1) ⊕ Fin n) ≃ {i : JointFullActionIndex n // i≠Sum.inr (Fin.last n)} where
  toFun i := ⟨jointTrimmedConstraintIndex n i,by
    rcases i with i | i
    · simp [jointTrimmedConstraintIndex]
    · intro h
      have hi := Sum.inr.inj h
      have he := congrArg Fin.val hi
      exact i.isLt.ne he⟩
  invFun i := i.val.elim Sum.inl (fun j ↦
    if h : j.val<n then Sum.inr ⟨j.val,h⟩ else Sum.inl 0)
  left_inv i := by rcases i with i | i <;> simp [jointTrimmedConstraintIndex,i.isLt]
  right_inv i := by
    obtain ⟨i,hi⟩ := i
    apply Subtype.ext
    rcases i with i | j
    · rfl
    · have h : j.val<n := by
        by_contra! hn
        apply hi
        congr 1
        apply Fin.ext
        have := j.isLt
        simp
        omega
      simp [jointTrimmedConstraintIndex,h]

theorem det_jointTrimmedConstraintGram_eq_adjugate (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) :
    (jointTrimmedConstraintMatrix S l r*(jointTrimmedConstraintMatrix S l r)ᴴ).det=
      (jointFullConstraintGram S l r).adjugate (.inr (Fin.last n)) (.inr (Fin.last n)) := by
  let C := jointFullConstraintMatrix S l r
  let T := jointTrimmedConstraintMatrix S l r
  let G := jointFullConstraintGram S l r
  let e := jointTrimmedConstraintIndexEquiv n
  let P := G.submatrix (fun i : {i : JointFullActionIndex n // i≠Sum.inr (Fin.last n)} ↦ i.val)
    (fun i : {i : JointFullActionIndex n // i≠Sum.inr (Fin.last n)} ↦ i.val)
  have h : T*Tᴴ=P.submatrix e e := by
    ext i j
    simp only [T,P,G,jointFullConstraintGram,jointTrimmedConstraintMatrix,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    rfl
  rw [h,Matrix.det_submatrix_equiv_self]
  exact (adjugate_diag_eq_det_delete G (.inr (Fin.last n))).symm

theorem det_jointTrimmedConstraintGram_mul_lengths (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) (hr : r (Fin.last n)≠0) :
    (jointTrimmedConstraintMatrix S l r*(jointTrimmedConstraintMatrix S l r)ᴴ).det*
      ((directionLengthSq l+directionLengthSq r : ℝ):ℂ)=
      (jointFullConstraintGram S l r).adjugate.trace*((‖r (Fin.last n)‖^2:ℝ):ℂ) := by
  rw [det_jointTrimmedConstraintGram_eq_adjugate]
  let G := jointFullConstraintGram S l r
  let v := jointFullConstraintNormal l r
  let i : JointFullActionIndex n := .inr (Fin.last n)
  have hG : G.IsHermitian := by
    unfold G jointFullConstraintGram
    rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hv : v i≠0 := by
    change -conj (r (Fin.last n))≠0
    have ht := (starRingEnd ℂ).injective.ne hr
    rw [map_zero] at ht
    exact neg_ne_zero.mpr ht
  have h := adjugate_diag_mul_unitKernelMass G hG v i hv (jointFullConstraintGram_mulVec_normal S l r)
  simpa only [v,i,jointFullConstraintNormal,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    norm_neg,Complex.norm_conj,directionLengthSq] using h

end NHBandPoisson
