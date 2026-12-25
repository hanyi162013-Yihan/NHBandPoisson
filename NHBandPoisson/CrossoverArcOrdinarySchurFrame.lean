module

public import NHBandPoisson.CrossoverArcOrdinaryFrameReadout
public import NHBandPoisson.CrossoverRankOneAffineBorder
public import NHBandPoisson.CrossoverRankOneSpatialRegression

/-! The ordinary cofactor ratios pull back to the noncentral
bordered Gaussian Schur frame under the ring-site reindexing. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

theorem crossoverArcPinnedCofactor_submatrix_equiv
    {R T : Type*} [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T]
    (Y Q D : Matrix R R ℂ) (e : T≃R) (j : R) :
    crossoverArcPinnedCofactor (Y.submatrix e e) (Q.submatrix e e) (D.submatrix e e) (e.symm j)=
      crossoverArcPinnedCofactor Y Q D j := by
  unfold crossoverArcPinnedCofactor
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  have he : ((Y*Q).submatrix e e).updateCol (e.symm j) (fun i ↦ ((D*Q).submatrix e e) i (e.symm j))=
      ((Y*Q).updateCol j (fun i ↦ (D*Q) i j)).submatrix e e := by
    rw [Matrix.submatrix_updateCol_equiv]
    simp
  rw [he,Matrix.det_submatrix_equiv_self]

theorem crossoverArcOrdinaryPinCofactorRatio_eq_reindexed_bordered {W l : ℕ}
    {R : Type*} [Fintype R] [DecidableEq R] (d : R≃Site W l)
    (Y Q : Matrix R R ℂ) (j : R) (b : Site W l→ℂ)
    (hQ : Q.det≠0) (hPin : ∀ i,(Y*Q) i j=0) :
    crossoverArcOrdinaryPinCofactorRatio (Y.submatrix d.symm d.symm) b=
      crossoverArcPinnedCofactor Y Q (Matrix.diagonal (b∘d)) j/crossoverArcPinnedCofactor Y Q 1 j := by
  let Y₀ := Y.submatrix d.symm d.symm
  let Q₀ := Q.submatrix d.symm d.symm
  let D := Matrix.diagonal (b∘d)
  have hD : D.submatrix d.symm d.symm=Matrix.diagonal b := by
    ext i k
    by_cases h : i=k
    · subst k
      simp [D]
    · simp [D,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (fun h' ↦ h (d.symm.injective h'))]
  have hQ₀ : Q₀.det≠0 := by unfold Q₀; rwa [Matrix.det_submatrix_equiv_self]
  have hPin₀ (i : Site W l) : (Y₀*Q₀) i (d j)=0 := by
    unfold Y₀ Q₀
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    exact hPin _
  have hOne : (1:Matrix R R ℂ).submatrix d.symm d.symm=1 := Matrix.submatrix_one_equiv _
  rw [crossoverArcOrdinaryPinCofactorRatio_eq_bordered Y₀ Q₀ (d j) b hQ₀ hPin₀,← hD,← hOne]
  have h₁ := crossoverArcPinnedCofactor_submatrix_equiv Y Q D d.symm j
  have h₂ := crossoverArcPinnedCofactor_submatrix_equiv Y Q 1 d.symm j
  simpa only [Y₀,Q₀,Equiv.symm_symm] using congrArg₂ (· / ·) h₁ h₂

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)

theorem crossoverArcOrdinaryPinCofactorRatio_eq_rankOneAffineBorder
    (d : R≃I) (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (u : U) (x : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) (b : I→ℂ) :
    let X := crossoverRankOneRegressedMatrix d q a u x
    let Y := X-a • (1:Matrix R R ℂ)
    (∀ i,(Y*u.val) i (Sum.inl 0)=0) →
      crossoverArcOrdinaryPinCofactorRatio
        (X.submatrix d.symm d.symm-a • (1:M)) b=
        crossoverRankOneAffineBorder d q a a u (fun i ↦ b (d i)*u.val i (Sum.inl 0)) x/
          crossoverRankOneAffineBorder d q a a u (u.val.col (Sum.inl 0)) x := by
  intro X Y hPin
  have hU : u.val.det≠0 := by
    have h := congrArg Matrix.det (complexUnitary_mul_conjTranspose u)
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact fun hz ↦ zero_ne_one (by simpa only [hz,zero_mul] using h)
  have h := crossoverArcOrdinaryPinCofactorRatio_eq_reindexed_bordered d Y u.val
    (Sum.inl 0) b hU hPin
  have hY : Y.submatrix d.symm d.symm=X.submatrix d.symm d.symm-a • (1:M) := by
    unfold Y
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply]
    · simp [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne h,
        Matrix.one_apply_ne (fun h' ↦ h (d.symm.injective h'))]
  have hFrame : Y*u.val=X*u.val-a • u.val := by
    unfold Y
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [hY] at h
  rw [h]
  unfold crossoverArcPinnedCofactor crossoverRankOneAffineBorder
  rw [hFrame,Matrix.one_mul]
  simp [X,Matrix.diagonal_mul,Function.comp_apply]
  rfl

theorem crossoverArcOrdinaryPinCofactorRatio_eq_rankOneAffineBorder_of_regularPivot
    (d : R≃I) (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (u : U) (x : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) (b : I→ℂ)
    (hu : ∀ i,(schurFlagRowPivotBlock
      (schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    crossoverArcOrdinaryPinCofactorRatio
      ((crossoverRankOneRegressedMatrix d q a u x).submatrix d.symm d.symm-a • (1:M)) b=
      crossoverRankOneAffineBorder d q a a u (fun i ↦ b (d i)*u.val i (Sum.inl 0)) x/
        crossoverRankOneAffineBorder d q a a u (u.val.col (Sum.inl 0)) x := by
  apply crossoverArcOrdinaryPinCofactorRatio_eq_rankOneAffineBorder
  intro i
  have hCols := crossoverRankOneSpatialRegressedMatrix_mul_columns d q (fun _ ↦ a) u x hu
  rw [crossoverRankOneSpatialRegressedMatrix_const d q] at hCols
  have h := congrArg (fun Q : Matrix R (Fin 1) ℂ ↦ Q i 0) hCols
  change (crossoverRankOneRegressedMatrix d q a u x*schurFlagUnitaryColumns u) i 0=
    (Matrix.diagonal (fun _ : R ↦ a)*schurFlagUnitaryColumns u) i 0 at h
  rw [Matrix.diagonal_mul] at h
  have hRow : (crossoverRankOneRegressedMatrix d q a u x*u.val) i (Sum.inl 0)=
      a*u.val i (Sum.inl 0) := by
    simpa only [schurFlagUnitaryColumns,Matrix.submatrix_apply,
      Matrix.mul_apply,id_eq] using h
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.smul_apply,hRow]
  exact sub_self _

end NHBandPoisson
