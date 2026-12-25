module

public import NHBandPoisson.ComplexCholesky
public import NHBandPoisson.SchurFlagFrameCoercivity
public import NHBandPoisson.SchurFlagRingFrameAction
public import NHBandPoisson.SchurFlagHaarRank

/-! Haar blocks have full column rank and hence admit positive-diagonal lower factors. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

private theorem schurFlagRingBlockMass_posDef_of_blockMinor (d : R ≃ Site W L) (hk : k ≤ W)
    (Q : Matrix R (Fin k) ℂ) (i : Fin L)
    (h : (Q.submatrix (schurFlagRingBlockEmbedding d i ∘ Fin.castLEEmb hk) id).det ≠ 0) :
    (schurFlagRingBlockMass d Q i).PosDef := by
  let a := Fin.castLEEmb hk
  let Y := flagActiveRows (schurFlagRingBlockEmbedding d i) * Q
  have hY : Y.submatrix a id = Q.submatrix (schurFlagRingBlockEmbedding d i ∘ a) id := by
    rw [show Y = _ from flagActiveRows_mul _ Q]
    rfl
  have hInj : Function.Injective Y.mulVec := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_det_ne_zero (hY ▸ h)
    exact congrArg (fun w : Fin W → ℂ ↦ w ∘ a) hxy
  have hM : schurFlagRingBlockMass d Q i = Yᴴ*Y := by
    simp only [Y,schurFlagRingBlockMass,flagConstraintCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hM]
  simpa only [Matrix.mul_one] using Matrix.PosDef.one.conjTranspose_mul_mul_same hInj

theorem ae_schurFlagRingBlockMass_posDef (d : R ≃ Site W L) (hW : 0 < W) (hk : k ≤ W) :
    ∀ᵐ u ∂complexUnitaryHaar R, ∀ i : Fin L,
      (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef := by
  apply Filter.eventually_all.mpr
  intro i
  let a : R → Fin k ↪ R := fun _ ↦ (Fin.castLEEmb hk).trans (schurFlagRingBlockEmbedding d i)
  let r := d.symm (i,⟨0,hW⟩)
  filter_upwards [ae_haarFlag_rowPivots_ne_zero a] with u hu
  apply schurFlagRingBlockMass_posDef_of_blockMinor d hk (schurFlagUnitaryColumns u) i
  have hM : schurFlagRowPivotBlock a (schurFlagUnitaryColumns u) r =
      ((schurFlagUnitaryColumns u).submatrix (schurFlagRingBlockEmbedding d i ∘ Fin.castLEEmb hk) id)ᵀ := by
    ext j l
    rfl
  have h := hu r
  rwa [hM,Matrix.det_transpose] at h

theorem exists_schurFlagRingLowerCholeskyFactors (d : R ≃ Site W L)
    (Q : Matrix R (Fin k) ℂ) (hQ : ∀ i, (schurFlagRingBlockMass d Q i).PosDef) :
    ∃ H : Fin L → (Matrix (Fin k) (Fin k) ℂ)ˣ,
      (∀ i, ((H i : Matrix (Fin k) (Fin k) ℂ)ᴴ).IsUpperTriangular) ∧
      (∀ i j, 0 < (H i : Matrix (Fin k) (Fin k) ℂ) j j) ∧
      (∀ i, frameMassGram (H i) = schurFlagRingBlockMass d Q i) := by
  choose U hU using fun i ↦ (existsUnique_complexCholeskyFactor _ (hQ i)).exists
  have hInv (i : Fin L) : IsUnit (U i)ᴴ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_conjTranspose]
      exact (isUnit_iff_ne_zero.mpr (hU i).det_ne_zero).star)
  let H (i : Fin L) := (hInv i).unit
  have hH (i : Fin L) : (H i : Matrix (Fin k) (Fin k) ℂ) = (U i)ᴴ := (hInv i).unit_spec
  refine ⟨H,?_,?_,?_⟩
  · intro i
    rw [hH,Matrix.conjTranspose_conjTranspose]
    exact (hU i).1
  · intro i j
    rw [hH,Matrix.conjTranspose_apply]
    change 0 < conj (U i j j)
    have hu := Complex.pos_iff.mp ((hU i).2.1 j)
    exact Complex.pos_iff.mpr ⟨by simpa only [Complex.conj_re] using hu.1,
      by rw [Complex.conj_im,← hu.2,neg_zero]⟩
  · intro i
    unfold frameMassGram
    rw [hH,Matrix.conjTranspose_conjTranspose]
    exact (hU i).2.2

end NHBandPoisson
