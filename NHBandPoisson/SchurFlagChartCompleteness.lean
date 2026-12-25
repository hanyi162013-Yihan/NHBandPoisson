module

public import NHBandPoisson.SchurFlagFrameNormalization
public import NHBandPoisson.SchurFlagRecenterFrame
public import NHBandPoisson.SchurFlagInvariantRank

/-! Turning the ordered eigenspace flag into its unique normalized Schur
coordinates whenever the leading minors are nonzero. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

theorem schurFlagCoordinate_eq_of_frame_and_upper (x y : E)
    (hF : schurFlagLocalFrame x = schurFlagLocalFrame y)
    (hA : schurFlagUpperDirection k m x = schurFlagUpperDirection k m y) : x = y := by
  have hB : schurFlagLowerDirection k m x = schurFlagLowerDirection k m y := by
    have h := congrArg Matrix.toRows₁ hF
    exact add_left_cancel (show 1 + schurFlagLowerDirection k m x =
      1 + schurFlagLowerDirection k m y from h)
  have hY : schurFlagComplementDirection k m x = schurFlagComplementDirection k m y :=
    congrArg Matrix.toRows₂ hF
  funext i
  rcases i with (i | i) | i
  · simpa only [schurFlagLowerDirection_apply_lower] using
      congrArg (fun T : Matrix (Fin k) (Fin k) ℂ ↦ T i.2.val i.1) hB
  · simpa only [schurFlagComplementDirection_apply] using
      congrArg (fun T : Matrix (Fin m) (Fin k) ℂ ↦ T i.2 i.1) hY
  · simpa only [schurFlagUpperDirection_apply_upper] using
      congrArg (fun T : Matrix (Fin k) (Fin k) ℂ ↦ T i.2.val i.1) hA

theorem schurFlagCoordinate_assemble
    (B T : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (hB : ∀ i j, i ≤ j → B i j = 0) (hT : T.IsUpperTriangular) :
    let x := schurFlagResidualReadout k m (B+T,Y)
    schurFlagLocalFrame x = Matrix.fromRows (1+B) Y ∧ schurFlagUpperDirection k m x = T := by
  intro x
  have hLower : schurFlagLowerDirection k m x = B := by
    ext i j
    by_cases hij : i ≤ j
    · rw [schurFlagLowerDirection_apply_of_le _ hij,hB i j hij]
    · let a : FlagLowerEntry k := ⟨j,i,lt_of_not_ge hij⟩
      change schurFlagLowerDirection k m x a.2.val a.1 = _
      rw [schurFlagLowerDirection_apply_lower]
      change (B+T) i j = B i j
      rw [Matrix.add_apply,hT (lt_of_not_ge hij),add_zero]
  refine ⟨?_,?_⟩
  · change Matrix.fromRows (1+schurFlagLowerDirection k m x) (schurFlagComplementDirection k m x) = _
    rw [hLower,show schurFlagComplementDirection k m x = Y from schurFlagComplementDirection_readout _ _]
  · ext i j
    by_cases hij : i ≤ j
    · let a : FlagUpperEntry k := ⟨j,i,hij⟩
      change schurFlagUpperDirection k m x a.2.val a.1 = _
      rw [schurFlagUpperDirection_apply_upper]
      change (B+T) i j = T i j
      rw [Matrix.add_apply,hB _ _ hij,zero_add]
    · rw [schurFlagUpperDirection_isUpperTriangular x (lt_of_not_ge hij),hT (lt_of_not_ge hij)]

theorem schurFlagLocalFrame_mulVec_injective (x : E) :
    Function.Injective (schurFlagLocalFrame x).mulVec := by
  intro u v h
  have he : schurFlagLocalTop x *ᵥ u = schurFlagLocalTop x *ᵥ v := by
    funext j
    exact congrFun h (Sum.inl j)
  exact Matrix.mulVec_injective_of_det_ne_zero (by simp : (schurFlagLocalTop x).det ≠ 0) he

/-- The Schur chart contains the ordered flag whenever the leading minors
of its eigenvectors are invertible. -/
theorem exists_schurFlagChartCoordinates_of_eigenframe
    (X : Matrix R R ℂ) (F : Matrix R (Fin k) ℂ) (z : Fin k → ℂ)
    (hF : ∀ j, (flagLeadingMinor F j).det ≠ 0)
    (hX : X*F = F * Matrix.diagonal z) :
    ∃ x : E, schurFlagLocalFrame x = F * flagBasisNormalizer F ∧
      X * schurFlagLocalFrame x = schurFlagLocalFrame x * schurFlagUpperDirection k m x ∧
      ∀ j, schurFlagUpperDirection k m x j j = z j := by
  let C := flagBasisNormalizer F
  let B := C⁻¹ * Matrix.diagonal z * C
  have hC := flagBasisNormalizer_isUpperTriangular F
  have hCdet := flagBasisNormalizer_det_ne_zero F hF
  have hCu := isUnit_iff_ne_zero.mpr hCdet
  have hCi := upperTriangular_nonsing_inv C hC
  have hD : (Matrix.diagonal z).IsUpperTriangular :=
    fun _ _ h ↦ Matrix.diagonal_apply_ne _ (ne_of_gt h)
  have hB : B.IsUpperTriangular := (hCi.mul hD).mul hC
  have hBd (j : Fin k) : B j j = z j := by
    have hh : C⁻¹ j j * C j j = 1 := by
      rw [← upperTriangular_mul_apply_diag C⁻¹ C hCi hC,Matrix.nonsing_inv_mul _ hCu,
        Matrix.one_apply_eq]
    change (C⁻¹ * Matrix.diagonal z * C) j j = _
    rw [upperTriangular_mul_apply_diag _ _ (hCi.mul hD) hC,
      upperTriangular_mul_apply_diag _ _ hCi hD,Matrix.diagonal_apply_eq,mul_right_comm,hh,one_mul]
  let y := flagBasisChartCoordinates F
  let L := schurFlagLowerDirection k m y
  let Y := schurFlagComplementDirection k m y
  let x := schurFlagResidualReadout k m (L+B,Y)
  have ⟨hFix,hUpper⟩ := schurFlagCoordinate_assemble L B Y
    (fun i j h ↦ schurFlagLowerDirection_apply_of_le y h) hB
  have hx : schurFlagLocalFrame x = F*C :=
    hFix.trans (schurFlagLocalFrame_flagBasisChartCoordinates F hF)
  refine ⟨x,hx,?_,fun j ↦ congrArg (fun T : Matrix (Fin k) (Fin k) ℂ ↦ T j j) hUpper |>.trans (hBd j)⟩
  rw [hx,show schurFlagUpperDirection k m x = B from hUpper,← Matrix.mul_assoc X F,hX]
  change F * Matrix.diagonal z * C = (F*C) * (C⁻¹ * Matrix.diagonal z * C)
  rw [← Matrix.mul_assoc (F*C),← Matrix.mul_assoc (F*C),
    Matrix.mul_nonsing_inv_cancel_right _ _ hCu]

@[simp] theorem det_flagLeadingMinor_schurFlagLocalFrame (x : E) (j : Fin k) :
    (flagLeadingMinor (schurFlagLocalFrame x) j).det = 1 := by
  let M := flagLeadingMinor (schurFlagLocalFrame x) j
  have hM : Mᵀ.IsUpperTriangular := by
    intro a b h
    exact schurFlagLocalTop_transpose_upper x
      (show flagPrefixIndex j b < flagPrefixIndex j a from h)
  have hdiag (a : Fin (j.val+1)) : Mᵀ a a = 1 :=
    schurFlagLocalTop_diag x (flagPrefixIndex j a)
  change M.det = 1
  rw [← Matrix.det_transpose M,Matrix.det_of_isUpperTriangular hM]
  simp only [hdiag,Finset.prod_const_one]

theorem flagBasisNormalizer_schurFlagLocalFrame (x : E) :
    flagBasisNormalizer (schurFlagLocalFrame x) = 1 := by
  symm
  refine flagBasisNormalizer_unique (schurFlagLocalFrame x) (fun _ ↦ by simp)
    1 (fun _ _ h ↦ Matrix.one_apply_ne (ne_of_gt h)) ?_
  intro j i
  rw [Matrix.mul_one]
  by_cases hi : i = Fin.last j.val
  · subst i
    simp only [flagPrefixIndex_last,Pi.single_eq_same]
    exact schurFlagLocalTop_diag x j
  · rw [Pi.single_eq_of_ne hi]
    have hle : flagPrefixIndex j i < j := by
      have h : i.val ≠ j.val := fun h ↦ hi (Fin.ext h)
      have h' := i.isLt
      change i.val < j.val
      omega
    exact schurFlagLocalTop_transpose_upper x (show flagPrefixIndex j i < j from hle)

theorem schurFlagAdjugateFrame_col_ne_zero_of_flagLeadingMinor
    (X : Matrix R R ℂ) (w : R) (z : Fin k → ℂ)
    (hF : ∀ j, (flagLeadingMinor (schurFlagAdjugateFrame X w z) j).det ≠ 0)
    (j : Fin k) :
    (schurFlagAdjugateFrame X w z).col j ≠ 0 := by
  intro hj
  let M := flagLeadingMinor (schurFlagAdjugateFrame X w z) j
  apply (Matrix.linearIndependent_cols_of_det_ne_zero (hF j)).ne_zero (Fin.last j.val)
  funext i
  change (schurFlagAdjugateFrame X w z) (Sum.inl (flagPrefixIndex j i))
    (flagPrefixIndex j (Fin.last j.val)) = 0
  rw [flagPrefixIndex_last]
  exact congrFun hj _

/-- Normalized chart coordinates are unique for an ordered tuple of
eigenvalues on the simple-spectrum locus. -/
theorem schurFlagCoordinate_unique_of_ordered_roots
    (X : Matrix R R ℂ) (hX : X.charpoly.Separable)
    (w : R) (z : Fin k → ℂ) (hi : Function.Injective z) (hz : ∀ j, X.charpoly.IsRoot (z j))
    (hF : ∀ j, (flagLeadingMinor (schurFlagAdjugateFrame X w z) j).det ≠ 0)
    (x y : E)
    (hIx : X * schurFlagLocalFrame x = schurFlagLocalFrame x * schurFlagUpperDirection k m x)
    (hIy : X * schurFlagLocalFrame y = schurFlagLocalFrame y * schurFlagUpperDirection k m y)
    (hDx : ∀ j, schurFlagUpperDirection k m x j j = z j)
    (hDy : ∀ j, schurFlagUpperDirection k m y j j = z j) : x = y := by
  let F := schurFlagAdjugateFrame X w z
  have hc (u : E)
      (hu : X * schurFlagLocalFrame u = schurFlagLocalFrame u * schurFlagUpperDirection k m u)
      (hd : ∀ j, schurFlagUpperDirection k m u j j = z j) :
      schurFlagLocalFrame u = F * flagBasisNormalizer F := by
    obtain ⟨T,hT,hTdet,hTF⟩ := exists_schurFlagAdjugateFrame_upper_factor X hX w z hz hi
      (schurFlagLocalFrame u) (schurFlagLocalFrame_mulVec_injective u)
      (schurFlagUpperDirection k m u) (schurFlagUpperDirection_isUpperTriangular u) hd hu
      (schurFlagAdjugateFrame_col_ne_zero_of_flagLeadingMinor X w z hF)
    have he : schurFlagLocalFrame u * flagBasisNormalizer (schurFlagLocalFrame u) =
        F * flagBasisNormalizer F := by
      rw [hTF]
      exact flagBasisNormalizer_mul_eq_of_upperTriangular F hF T hT hTdet
    rwa [flagBasisNormalizer_schurFlagLocalFrame,Matrix.mul_one] at he
  have hFr : schurFlagLocalFrame x = schurFlagLocalFrame y := (hc x hIx hDx).trans (hc y hIy hDy).symm
  apply schurFlagCoordinate_eq_of_frame_and_upper x y hFr
  have hm : schurFlagLocalFrame x * schurFlagUpperDirection k m x =
      schurFlagLocalFrame x * schurFlagUpperDirection k m y := by
    rw [← hIx,hFr,hIy]
  ext i j
  have he := schurFlagLocalFrame_mulVec_injective x
    (show (schurFlagLocalFrame x) *ᵥ (schurFlagUpperDirection k m x).col j =
      (schurFlagLocalFrame x) *ᵥ (schurFlagUpperDirection k m y).col j from
      congrArg (fun M : Matrix R (Fin k) ℂ ↦ M.col j) hm)
  exact congrFun he i

/-- A simple ordered tuple determines exactly one point of the affine
Schur chart when its adjugate flag has nonzero leading minors. -/
theorem existsUnique_schurFlagChartCoordinates_of_ordered_roots
    (X : Matrix R R ℂ) (hX : X.charpoly.Separable)
    (w : R) (z : Fin k → ℂ) (hi : Function.Injective z) (hz : ∀ j, X.charpoly.IsRoot (z j))
    (hF : ∀ j, (flagLeadingMinor (schurFlagAdjugateFrame X w z) j).det ≠ 0) :
    ∃! x : E,
      X * schurFlagLocalFrame x = schurFlagLocalFrame x * schurFlagUpperDirection k m x ∧
      ∀ j, schurFlagUpperDirection k m x j j = z j := by
  have hEig : X * schurFlagAdjugateFrame X w z =
      schurFlagAdjugateFrame X w z * Matrix.diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact (congrFun (schurFlagAdjugateFrame_col_eigen X w z j (hz j)) i).trans (mul_comm _ _)
  obtain ⟨x,_,hx,hDx⟩ := exists_schurFlagChartCoordinates_of_eigenframe _ _ _ hF hEig
  refine ⟨x,⟨hx,hDx⟩,?_⟩
  exact fun y hy ↦ schurFlagCoordinate_unique_of_ordered_roots X hX w z hi hz hF
    y x hy.1 hx hy.2 hDx

end NHBandPoisson
