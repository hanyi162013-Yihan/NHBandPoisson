module

public import NHBandPoisson.SchurFlagChartRecovery
public import NHBandPoisson.PinnedIntervalCandidateIdentity

/-! The flag chart in which the leading square minors of an ordered
basis are invertible. Column normalization uses the corresponding
leading system, so it preserves every initial span. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {k m : ℕ}

def flagPrefixIndex (j : Fin k) : Fin (j.val + 1) ↪ Fin k where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩
  inj' _ _ h := Fin.ext (congrArg (fun t : Fin k ↦ t.val) h)

@[simp] theorem flagPrefixIndex_last (j : Fin k) :
    flagPrefixIndex j (Fin.last j.val) = j := Fin.ext rfl

theorem mem_range_flagPrefixIndex_iff {j i : Fin k} :
    i ∈ range (flagPrefixIndex j) ↔ i ≤ j := by
  constructor
  · rintro ⟨a,rfl⟩
    exact Nat.le_of_lt_succ a.isLt
  · intro h
    exact ⟨⟨i.val,Nat.lt_succ_of_le h⟩,Fin.ext rfl⟩

def flagLeadingMinor (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) (j : Fin k) :
    Matrix (Fin (j.val + 1)) (Fin (j.val + 1)) ℂ :=
  V.submatrix (Sum.inl ∘ flagPrefixIndex j) (flagPrefixIndex j)

def flagBasisNormalizer (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  .of fun i j ↦
    if h : i ≤ j then
      ((flagLeadingMinor V j)⁻¹ *ᵥ Pi.single (Fin.last j.val) 1) ⟨i.val, Nat.lt_succ_of_le h⟩
    else 0

theorem flagBasisNormalizer_isUpperTriangular (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) :
    IsUpperTriangular (flagBasisNormalizer V) := by
  intro i j hij
  exact dite_eq_right (not_le_of_gt hij)

private theorem flagBasisNormalizer_apply_prefix
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) (j : Fin k) (i : Fin (j.val + 1)) :
    flagBasisNormalizer V (flagPrefixIndex j i) j =
      ((flagLeadingMinor V j)⁻¹ *ᵥ Pi.single (Fin.last j.val) 1) i := by
  have h : flagPrefixIndex j i ≤ j := Nat.le_of_lt_succ i.isLt
  exact dite_eq_left h

theorem flagBasisNormalizer_mul_apply_prefix
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) (j : Fin k)
    (hj : (flagLeadingMinor V j).det ≠ 0) (i : Fin (j.val + 1)) :
    (V * flagBasisNormalizer V) (Sum.inl (flagPrefixIndex j i)) j =
      (Pi.single (Fin.last j.val) (1 : ℂ) : Fin (j.val+1) → ℂ) i := by
  rw [Matrix.mul_apply]
  rw [sum_eq_sum_embedding_of_zero_outside (flagPrefixIndex j) _ (fun l hl ↦ by
    have h := not_le.mp (mt mem_range_flagPrefixIndex_iff.mpr hl)
    rw [flagBasisNormalizer_isUpperTriangular V h,mul_zero])]
  simp only [flagBasisNormalizer_apply_prefix]
  change (flagLeadingMinor V j *ᵥ ((flagLeadingMinor V j)⁻¹ *ᵥ
    Pi.single (Fin.last j.val) (1 : ℂ))) i = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj),Matrix.one_mulVec]

theorem flagBasisNormalizer_mul_apply_diag
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) (j : Fin k)
    (hj : (flagLeadingMinor V j).det ≠ 0) :
    (V * flagBasisNormalizer V) (Sum.inl j) j = 1 := by
  simpa only [flagPrefixIndex_last,Pi.single_eq_same] using
    flagBasisNormalizer_mul_apply_prefix V j hj (Fin.last j.val)

theorem flagBasisNormalizer_mul_apply_above
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) {i j : Fin k} (hij : i < j)
    (hj : (flagLeadingMinor V j).det ≠ 0) :
    (V * flagBasisNormalizer V) (Sum.inl i) j = 0 := by
  let a : Fin (j.val + 1) := ⟨i.val,Nat.lt_succ_of_le hij.le⟩
  have ha : a ≠ Fin.last j.val := fun h ↦ ne_of_lt hij (Fin.ext (congrArg (fun t : Fin (j.val+1) ↦ t.val) h))
  have h := flagBasisNormalizer_mul_apply_prefix V j hj a
  rw [Pi.single_eq_of_ne ha] at h
  exact h

theorem flagBasisNormalizer_det_ne_zero
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ)
    (hV : ∀ j, (flagLeadingMinor V j).det ≠ 0) :
    (flagBasisNormalizer V).det ≠ 0 := by
  let M := (V * flagBasisNormalizer V).submatrix Sum.inl id
  have hTri : Mᵀ.IsUpperTriangular := by
    intro i j h
    exact flagBasisNormalizer_mul_apply_above V h (hV i)
  have hDiag (j : Fin k) : Mᵀ j j = 1 :=
    flagBasisNormalizer_mul_apply_diag V j (hV j)
  have hdet : M.det = 1 := by
    rw [← Matrix.det_transpose M,Matrix.det_of_isUpperTriangular hTri]
    change (∏ j, Mᵀ j j) = 1
    simp only [hDiag,Finset.prod_const_one]
  have hM : M = (V.submatrix Sum.inl id) * flagBasisNormalizer V := by
    ext i j
    rfl
  rw [hM,Matrix.det_mul] at hdet
  intro hz
  rw [hz,mul_zero] at hdet
  exact zero_ne_one hdet

/-- The leading systems determine the upper-triangular normalizer uniquely. -/
theorem flagBasisNormalizer_unique (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ)
    (hV : ∀ j, (flagLeadingMinor V j).det ≠ 0)
    (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular)
    (hNorm : ∀ (j : Fin k) (i : Fin (j.val+1)),
      (V*T) (Sum.inl (flagPrefixIndex j i)) j =
        (Pi.single (Fin.last j.val) (1 : ℂ) : Fin (j.val+1) → ℂ) i) :
    T = flagBasisNormalizer V := by
  ext i j
  by_cases h : i ≤ j
  · obtain ⟨a,rfl⟩ := mem_range_flagPrefixIndex_iff.mpr h
    rw [flagBasisNormalizer_apply_prefix]
    let t (b : Fin (j.val+1)) := T (flagPrefixIndex j b) j
    have ht : flagLeadingMinor V j *ᵥ t = Pi.single (Fin.last j.val) 1 := by
      funext b
      specialize hNorm j b
      rw [Matrix.mul_apply] at hNorm
      rw [sum_eq_sum_embedding_of_zero_outside (flagPrefixIndex j) _ (fun l hl ↦ by
        have hlt := not_le.mp (mt mem_range_flagPrefixIndex_iff.mpr hl)
        rw [hT hlt,mul_zero])] at hNorm
      exact hNorm
    have ht' : t = (flagLeadingMinor V j)⁻¹ *ᵥ Pi.single (Fin.last j.val) 1 := by
      rw [← ht,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (hV j)),Matrix.one_mulVec]
    exact congrFun ht' a
  · rw [hT (not_le.mp h),flagBasisNormalizer_isUpperTriangular V (not_le.mp h)]

theorem flagLeadingMinor_mul (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ)
    (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular) (j : Fin k) :
    flagLeadingMinor (V*T) j =
      flagLeadingMinor V j * T.submatrix (flagPrefixIndex j) (flagPrefixIndex j) := by
  ext a b
  simp only [flagLeadingMinor,Matrix.submatrix_apply,Function.comp_apply,Matrix.mul_apply]
  rw [sum_eq_sum_embedding_of_zero_outside (flagPrefixIndex j) _ (fun l hl ↦ by
    have hlt := not_le.mp (mt mem_range_flagPrefixIndex_iff.mpr hl)
    have hb : flagPrefixIndex j b ≤ j := Nat.le_of_lt_succ b.isLt
    rw [hT (hb.trans_lt hlt),mul_zero])]

private theorem flagLeadingMinor_mul_det_ne_zero
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ)
    (hV : ∀ j, (flagLeadingMinor V j).det ≠ 0)
    (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular) (hdet : T.det ≠ 0)
    (j : Fin k) :
    (flagLeadingMinor (V*T) j).det ≠ 0 := by
  let U := T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)
  have hU : U.IsUpperTriangular := by
    intro a b h
    exact hT (show flagPrefixIndex j b < flagPrefixIndex j a from h)
  have hd : U.det ≠ 0 := hU.det_ne_zero_iff.mpr
    (fun a ↦ hT.det_ne_zero_iff.mp hdet (flagPrefixIndex j a))
  rw [flagLeadingMinor_mul V T hT,Matrix.det_mul]
  exact mul_ne_zero (hV j) hd

/-- Changing the ordered basis by an invertible upper-triangular factor
gives exactly the same normalized frame. -/
theorem flagBasisNormalizer_mul_eq_of_upperTriangular
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ)
    (hV : ∀ j, (flagLeadingMinor V j).det ≠ 0)
    (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular) (hdet : T.det ≠ 0) :
    (V*T) * flagBasisNormalizer (V*T) = V * flagBasisNormalizer V := by
  rw [Matrix.mul_assoc]
  congr 1
  apply flagBasisNormalizer_unique V hV
  · exact hT.mul (flagBasisNormalizer_isUpperTriangular (V*T))
  · intro j i
    rw [← Matrix.mul_assoc]
    exact flagBasisNormalizer_mul_apply_prefix _ j
      (flagLeadingMinor_mul_det_ne_zero V hV T hT hdet j) i

/-- Coordinates of the normalized frame. The upper chart coordinates of
this vector are zero, since they are reserved for the Schur matrix. -/
def flagBasisChartCoordinates (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) :
    SchurFlagChartCoordinates k m :=
  let N := V * flagBasisNormalizer V
  schurFlagResidualReadout k m (N.toRows₁ - 1, N.toRows₂)

theorem schurFlagLocalFrame_flagBasisChartCoordinates
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ)
    (hV : ∀ j, (flagLeadingMinor V j).det ≠ 0) :
    schurFlagLocalFrame (flagBasisChartCoordinates V) = V * flagBasisNormalizer V := by
  let N := V * flagBasisNormalizer V
  have hLower (i j : Fin k) (h : i ≤ j) : (N.toRows₁ - 1) i j = 0 := by
    rw [Matrix.sub_apply]
    by_cases he : i = j
    · subst j
      change (V * flagBasisNormalizer V) (Sum.inl i) i - (1 : Matrix (Fin k) (Fin k) ℂ) i i = 0
      rw [flagBasisNormalizer_mul_apply_diag V i (hV i),Matrix.one_apply_eq,sub_self]
    · change (V * flagBasisNormalizer V) (Sum.inl i) j - (1 : Matrix (Fin k) (Fin k) ℂ) i j = 0
      rw [flagBasisNormalizer_mul_apply_above V (lt_of_le_of_ne h he) (hV j),
        Matrix.one_apply_ne he,sub_self]
  change schurFlagLocalFrame (schurFlagResidualReadout k m (N.toRows₁ - 1,N.toRows₂)) = N
  rw [schurFlagLocalFrame_readout _ _ hLower,add_comm,sub_add_cancel,Matrix.fromRows_toRows]

end NHBandPoisson
