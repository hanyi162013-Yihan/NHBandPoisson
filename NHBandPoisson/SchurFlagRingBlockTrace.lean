module

public import NHBandPoisson.SchurFlagRingHaarCoarea
public import NHBandPoisson.SchurFlagBlockDensity

/-! Grouping the Gaussian row-action densities by cyclic band block. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

def schurFlagRingBlockEmbedding (d : R ≃ Site W L) (i : Fin L) : Fin W ↪ R :=
  ⟨fun j ↦ d.symm (i,j), fun _ _ h ↦ congrArg Prod.snd (d.symm.injective h)⟩

def schurFlagRingActiveEmbedding (d : R ≃ Site W L) (i : Fin L) :
    {p : Site W L // Adjacent i p.1} ↪ R :=
  ⟨fun p ↦ d.symm p.val, fun _ _ h ↦ Subtype.ext (d.symm.injective h)⟩

def schurFlagRingRawBlockCovariance (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) (i : Fin L) :
    Matrix (Fin k) (Fin k) ℂ :=
  let e := schurFlagRingActiveEmbedding d i
  flagConstraintCovariance ((flagActiveRows e)ᴴ * flagActiveRows e) V

def schurFlagRingBlockMass (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) (i : Fin L) :
    Matrix (Fin k) (Fin k) ℂ :=
  let f := schurFlagRingBlockEmbedding d i
  flagConstraintCovariance ((flagActiveRows f)ᴴ * flagActiveRows f) V

private def schurFlagRingActiveEquiv (d : R ≃ Site W L) (i : Fin L) (j : Fin W) :
    SchurFlagActiveLabel (schurFlagReindexedRingSupport d) (schurFlagRingBlockEmbedding d i j) ≃
      {p : Site W L // Adjacent i p.1} where
  toFun p := ⟨d p.val,by
    have h := p.property
    change Adjacent (d (d.symm (i,j))).1 (d p.val).1 at h
    rwa [d.apply_symm_apply] at h⟩
  invFun p := ⟨d.symm p.val,by
    change Adjacent (d (d.symm (i,j))).1 (d (d.symm p.val)).1
    simpa only [d.apply_symm_apply] using p.property⟩
  left_inv p := Subtype.ext (d.symm_apply_apply p.val)
  right_inv p := Subtype.ext (d.apply_symm_apply p.val)

private theorem schurFlagRingSplitConstraint_apply
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (V : Matrix R (Fin k) ℂ) (i : Fin L) (j : Fin W) :
    let S := schurFlagReindexedRingSupport d
    let r := schurFlagRingBlockEmbedding d i j
    let e := (schurFlagSupportedRowEquiv S q r).trans (schurFlagRingActiveEquiv d i j)
    schurFlagSplitConstraint S q V r =
      (flagRestrictedRowAction (schurFlagRingActiveEmbedding d i) V).submatrix id e := by
  intro S r e
  unfold flagRestrictedRowAction
  rw [flagActiveRows_mul]
  ext a (b|b)
  · change V ((q r b).val) a =
      V (d.symm (d ((schurFlagSupportedRowEquiv S q r (.inl b)).val))) a
    simp only [d.symm_apply_apply,schurFlagSupportedRowEquiv_inl]
  · change V b.val.val a =
      V (d.symm (d ((schurFlagSupportedRowEquiv S q r (.inr b)).val))) a
    simp only [d.symm_apply_apply,schurFlagSupportedRowEquiv_inr]

theorem schurFlagRingSplitConstraint_gram_eq
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (V : Matrix R (Fin k) ℂ) (i : Fin L) (j : Fin W) :
    let S := schurFlagReindexedRingSupport d
    let r := schurFlagRingBlockEmbedding d i j
    let C := schurFlagSplitConstraint S q V r
    C * Cᴴ = (schurFlagRingRawBlockCovariance d V i)ᵀ := by
  intro S r C
  let D := flagRestrictedRowAction (schurFlagRingActiveEmbedding d i) V
  let e := (schurFlagSupportedRowEquiv S q r).trans (schurFlagRingActiveEquiv d i j)
  have he : C = D.submatrix id e := schurFlagRingSplitConstraint_apply d q V i j
  have h := flagRestrictedRowAction_gram (schurFlagRingActiveEmbedding d i) V
  change D * Dᴴ = (schurFlagRingRawBlockCovariance d V i)ᵀ at h
  rw [← h,he]
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact e.sum_comp (fun l ↦ D a l * star (D b l))

theorem schurFlagRingRawBlockCovariance_posDef
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (V : Matrix R (Fin k) ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) V r).det ≠ 0) (i : Fin L) :
    (schurFlagRingRawBlockCovariance d V i).PosDef := by
  let j : Fin W := ⟨0,hW⟩
  let r := schurFlagRingBlockEmbedding d i j
  let S := schurFlagReindexedRingSupport d
  let C := schurFlagSplitConstraint S q V r
  let Y := flagActiveRows (schurFlagRingActiveEmbedding d i) * V
  have hGram := schurFlagSplitConstraint_gram_ne_zero S q V r (hV r)
  have hD : (schurFlagRingRawBlockCovariance d V i).det ≠ 0 := by
    have he : C*Cᴴ = (schurFlagRingRawBlockCovariance d V i)ᵀ := schurFlagRingSplitConstraint_gram_eq d q V i j
    rwa [he,Matrix.det_transpose] at hGram
  have hP : (schurFlagRingRawBlockCovariance d V i).PosSemidef := by
    have he : schurFlagRingRawBlockCovariance d V i = Yᴴ*Y := by
      unfold schurFlagRingRawBlockCovariance flagConstraintCovariance Y
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact hP.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD))

private theorem gaussianConstraintRowDensity_eq_of_gram
    {J J' : Type*} [Fintype J] [Fintype J']
    (σ : ℝ≥0) (C : Matrix (Fin k) J ℂ) (D : Matrix (Fin k) J' ℂ) (b : Fin k → ℂ)
    (h : C * Cᴴ = D * Dᴴ) : gaussianConstraintRowDensity σ C b = gaussianConstraintRowDensity σ D b := by
  unfold gaussianConstraintRowDensity
  rw [h]

set_option maxHeartbeats 1800000 in
theorem schurFlagRowConstraintDensity_eq_ringRawBlockTrace
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) V r).det ≠ 0) :
    schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) q σ V A =
      ∏ i : Fin L,
        ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ ^ (k*W) *
          Real.exp (-(Aᴴ * schurFlagRingBlockMass d V i * A * (schurFlagRingRawBlockCovariance d V i)⁻¹).trace.re /
            (2 * (σ : ℝ))) / (schurFlagRingRawBlockCovariance d V i).det.re ^ W) := by
  let S := schurFlagReindexedRingSupport d
  let C (i : Fin L) := schurFlagRingRawBlockCovariance d V i
  let T (i : Fin L) := schurFlagRingBlockMass d V i
  let f (i : Fin L) := schurFlagRingBlockEmbedding d i
  let e (i : Fin L) := schurFlagRingActiveEmbedding d i
  let J (r : R) := gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q V r) ((V*A) r)
  change (∏ r : R, J r) = _
  rw [← d.symm.prod_comp J,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have hG (j : Fin W) :
      J (d.symm (i,j)) = gaussianConstraintRowDensity σ (flagRestrictedRowAction (e i) V)
        ((flagActiveRows (f i) * V * A) j) := by
    have hT : (flagActiveRows (f i) * V * A) = (V*A).submatrix (f i) id := by
      rw [Matrix.mul_assoc,flagActiveRows_mul]
    rw [hT]
    change gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q V (f i j)) ((V*A) (f i j)) =
      gaussianConstraintRowDensity σ (flagRestrictedRowAction (e i) V) ((V*A) (f i j))
    apply gaussianConstraintRowDensity_eq_of_gram
    exact (schurFlagRingSplitConstraint_gram_eq d q V i j).trans
      (flagRestrictedRowAction_gram (e i) V).symm
  simp_rw [hG]
  have h := prod_gaussianConstraintRowDensity_eq_trace hσ (e i) (f i) V A
    (schurFlagRingRawBlockCovariance_posDef d q hW V hV i)
  simpa only [Fintype.card_fin,schurFlagRingBlockMass,schurFlagRingRawBlockCovariance,e,f] using h

end NHBandPoisson
