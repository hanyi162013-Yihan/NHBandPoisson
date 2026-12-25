module

public import NHBandPoisson.AlignedDiagonalExpansion
public import NHBandPoisson.DeterminantColumnSplit

/-! The transverse factors separate from the amplitude minors in Appendix B.1. -/

@[expose] public section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Preserve the indicated principal submatrix and put zeros elsewhere. -/
def maskMoment {I : Type*} [DecidableEq I] (s : Finset I) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j ↦ if i ∈ s ∧ j ∈ s then A i j else 0

theorem maskMoment_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) {A : Matrix I I ℂ} (hA : A.PosSemidef) : (maskMoment s A).PosSemidef := by
  let P : Matrix I I ℂ := Matrix.diagonal (fun i ↦ if i ∈ s then 1 else 0)
  have hP : Pᴴ = P := by
    unfold P
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  have he : maskMoment s A = Pᴴ * A * P := by
    rw [hP]
    ext i j
    change (if i ∈ s ∧ j ∈ s then A i j else 0) =
      (Matrix.diagonal (fun i ↦ if i ∈ s then (1 : ℂ) else 0) * A *
        Matrix.diagonal (fun i ↦ if i ∈ s then (1 : ℂ) else 0)) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj]
  rw [he]
  exact hA.conjTranspose_mul_mul_same P

theorem spreadAlignedMoments_posSemidef (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (s : Finset (Site W ℓ)) (r : {i : Site W ℓ // i ∉ s}) :
    (spreadAlignedMoments b a z μ s r).PosSemidef := by
  dsimp only [spreadAlignedMoments]
  apply Matrix.PosSemidef.add ((centeredAlignedRowMoment_posSemidef b a z μ r.val).submatrix _)
  let u (c : {i : Site W ℓ // i ∉ s}) := scaledAlignedMean b a z μ (r.val.1, a) c.val
  have h := (Matrix.posSemidef_vecMulVec_self_star u).smul
    (show 0 ≤ ((survivingBlockRows s r.val.1).card : ℝ)⁻¹ by positivity)
  have he : star u = (fun c ↦ conj (u c)) := rfl
  rw [he] at h
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul, u] using h

/-- The distinguished sites surviving any transverse shift selection. -/
def survivingAmplitudeColumns (a : Fin W) (s : Finset (Site W ℓ)) :
    Finset {r : Site W ℓ // r ∉ s} :=
  Finset.univ.filter (fun r ↦ r.val.2 = a)

/-- The transverse covariance in surviving coordinates is independent of μ. -/
noncomputable def transverseMinorMoments (a : Fin W) (s : Finset (Site W ℓ))
    (r : {i : Site W ℓ // i ∉ s}) : Matrix {i : Site W ℓ // i ∉ s} {i : Site W ℓ // i ∉ s} ℂ :=
  Matrix.of fun c d ↦ if c.val.2 ≠ a ∧ d.val.2 ≠ a ∧ c = d ∧ Adjacent r.val.1 c.val.1
    then (entryVariance W : ℂ) else 0

private theorem scaledDistinguishedMean_transverse_zero
    (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ) (hb : μ b = 1)
    (k : Fin ℓ) (c : Site W ℓ) (hc : c.2 ≠ a) :
    scaledAlignedMean b a z μ (k, a) c = 0 := by
  have h : (k, a) ≠ c := fun e ↦ hc (congrArg Prod.snd e.symm)
  simp [scaledAlignedMean, jacobianRowMean_aligned_transverse b a z μ hb (k, a) c hc, h]

private theorem centeredAlignedRowMoment_cross_zero (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) (r c d : Site W ℓ)
    (h : ¬ (c.2 = a ↔ d.2 = a)) :
    centeredAlignedRowMoment b a z μ r c d = 0 := by
  have hcd : c ≠ d := fun he ↦ h (he ▸ Iff.rfl)
  rw [centeredAlignedRowMoment_projection b a z μ hμ hb]
  by_cases hc : c.2 = a
  · have hd : d.2 ≠ a := fun hd ↦ h (iff_of_true hc hd)
    simp [alignedVector, hd, hcd]
  · simp [alignedVector, hc, hcd]

/-- The transverse piece of a spread row has no mass-dependent entries. -/
theorem transverseMask_spreadAlignedMoments_eq (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) (hb : μ b = 1)
    (s : Finset (Site W ℓ)) (r : {i : Site W ℓ // i ∉ s}) :
    maskMoment ((survivingAmplitudeColumns a s)ᶜ) (spreadAlignedMoments b a z μ s r) =
      transverseMinorMoments a s r := by
  ext c d
  by_cases hc : c.val.2 = a <;> by_cases hd : d.val.2 = a <;>
    simp [maskMoment, survivingAmplitudeColumns, transverseMinorMoments, hc, hd]
  simp only [spreadAlignedMoments, Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, scaledDistinguishedMean_transverse_zero b a z μ hb _ c.val hc,
    zero_mul, smul_zero, add_zero]
  rw [centeredAlignedRowMoment_transverse b a z μ hμ hb r.val c.val d.val hc hd]
  simp only [Subtype.coe_inj]

/-- The exact expansion over surviving amplitude and transverse rows. -/
theorem determinantMoment_spreadAligned_split_columns (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) (s : Finset (Site W ℓ)) :
    determinantMoment (spreadAlignedMoments b a z μ s) =
      ∑ rows : Finset {i : Site W ℓ // i ∉ s},
        if h : rows.card = (survivingAmplitudeColumns a s).card then
          assignedMinorProduct (fun r ↦ maskMoment (survivingAmplitudeColumns a s)
            (spreadAlignedMoments b a z μ s r)) (transverseMinorMoments a s)
            rows (survivingAmplitudeColumns a s) h else 0 := by
  let I := {i : Site W ℓ // i ∉ s}
  let cols := survivingAmplitudeColumns a s
  let M := spreadAlignedMoments b a z μ s
  let A (r : I) := maskMoment cols (M r)
  let B (r : I) := maskMoment colsᶜ (M r)
  have hB : B = transverseMinorMoments a s :=
    funext (transverseMask_spreadAlignedMoments_eq b a z μ hμ hb s)
  have he : M = fun r ↦ A r + B r := by
    funext r
    ext c d
    have hz (hc : ¬ (c.val.2 = a ↔ d.val.2 = a)) : M r c d = 0 := by
      dsimp only [M, spreadAlignedMoments, Matrix.add_apply, Matrix.submatrix_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply]
      rw [centeredAlignedRowMoment_cross_zero b a z μ hμ hb r.val c.val d.val hc, zero_add]
      by_cases hc' : c.val.2 = a
      · have hd' : d.val.2 ≠ a := fun hd' ↦ hc (iff_of_true hc' hd')
        rw [scaledDistinguishedMean_transverse_zero b a z μ hb _ d.val hd', map_zero, mul_zero, smul_zero]
      · rw [scaledDistinguishedMean_transverse_zero b a z μ hb _ c.val hc', zero_mul, smul_zero]
    by_cases hc : c.val.2 = a <;> by_cases hd : d.val.2 = a <;>
      simp [A, B, cols, maskMoment, survivingAmplitudeColumns, hc, hd, hz]
  have hAp (i : I) : (A i).PosSemidef := maskMoment_posSemidef _ (spreadAlignedMoments_posSemidef b a z μ s i)
  have hBp (i : I) : (B i).PosSemidef := maskMoment_posSemidef _ (spreadAlignedMoments_posSemidef b a z μ s i)
  have hAs (i j k : I) (h : j ∉ cols ∨ k ∉ cols) : A i j k = 0 := by
    rcases h with h | h <;> simp [A, maskMoment, h]
  have hBs (i j k : I) (h : j ∈ cols ∨ k ∈ cols) : B i j k = 0 := by
    rcases h with h | h <;> simp [B, maskMoment, h]
  change determinantMoment M = _
  rw [he, determinantMoment_split_columns A B cols hAs hBs hAp hBp, hB]

end NHBandPoisson
