module

public import NHBandPoisson.OpenBox
public import NHBandPoisson.SimpleSpectrum

/-! The spectra and fixed-parameter minors of Gaussian boxes. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The symbolic matrix in the independent entries of the open box. -/
noncomputable def symbolicOpenMatrix (W ℓ : ℕ) :
    Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial (OpenDirectedEntry W ℓ) ℂ) :=
  fun i j ↦ if h : OpenAdjacent i.1 j.1 then MvPolynomial.X ⟨(i,j),h⟩ else 0

theorem symbolicOpenMatrix_map_eval (x : OpenDirectedEntry W ℓ → ℂ) :
    (symbolicOpenMatrix W ℓ).map (MvPolynomial.eval x) = assembleOpen x := by
  ext i j
  by_cases h : OpenAdjacent i.1 j.1 <;> simp [symbolicOpenMatrix, assembleOpen, h]

theorem diagonal_realizable_open (d : Site W ℓ → ℂ) :
    ∃ x : OpenDirectedEntry W ℓ → ℂ, assembleOpen x = Matrix.diagonal d := by
  refine ⟨fun p ↦ if p.val.1 = p.val.2 then d p.val.1 else 0, ?_⟩
  ext i j
  by_cases h : OpenAdjacent i.1 j.1
  · simp [assembleOpen, h, Matrix.diagonal_apply]
  · have hne : i ≠ j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    simp [assembleOpen, h, hne]

theorem ae_openCharpoly_separable (hW : 0 < W) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, A.charpoly.Separable := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  let p := spectralResultant (symbolicOpenMatrix W ℓ)
  have hEval (x : OpenDirectedEntry W ℓ → ℂ) : MvPolynomial.eval x p = spectralResultant (assembleOpen x) := by
    unfold p
    rw [← spectralResultant_map, symbolicOpenMatrix_map_eval]
  have hp : p ≠ 0 := by
    let e := Fintype.equivFin (Site W ℓ)
    let d (i : Site W ℓ) : ℂ := ((e i).val : ℂ)
    have hd : Function.Injective d := by
      intro i j hs
      apply e.injective
      apply Fin.ext
      change ((e i).val : ℂ) = ((e j).val : ℂ) at hs
      exact_mod_cast hs
    obtain ⟨x, hx⟩ := diagonal_realizable_open d
    have hs : (Matrix.diagonal d).charpoly.Separable := by
      rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
      exact hd
    intro hzero
    have h := (spectralResultant_ne_zero_iff _).2 hs
    rw [← hx, ← hEval, hzero, map_zero] at h
    exact h rfl
  rw [openMatrixLaw, (measurableEmbedding_assembleOpen W ℓ).ae_map_iff]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) p hp] with x hx
  exact (spectralResultant_ne_zero_iff _).1 (by rwa [hEval] at hx)

private theorem ae_det_shift_submatrix_ne_zero {E J : Type*}
    [Fintype E] [Fintype J] [DecidableEq J] {S : Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial E ℂ)}
    {A : (E → ℂ) → BandMatrix W ℓ} (hW : 0 < W) (A_meas : MeasurableEmbedding A)
    (hEval : ∀ x, S.map (MvPolynomial.eval x) = A x)
    (hDiag : ∀ d, ∃ x, A x = Matrix.diagonal d) (j : J ↪ Site W ℓ) (z : ℂ) :
    ∀ᵐ M ∂(Measure.pi fun _ : E ↦ entryLaw W).map A,
      ((M.submatrix j j) - z • (1 : Matrix J J ℂ)).det ≠ 0 := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  let p := (S.submatrix j j - (MvPolynomial.C z : MvPolynomial E ℂ) • (1 : Matrix J J (MvPolynomial E ℂ))).det
  have hpEval (x : E → ℂ) : MvPolynomial.eval x p =
      ((A x).submatrix j j - z • (1 : Matrix J J ℂ)).det := by
    unfold p
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i k
    have hEntry := congrArg (fun M : BandMatrix W ℓ ↦ M (j i) (j k)) (hEval x)
    change MvPolynomial.eval x (S (j i) (j k)) = A x (j i) (j k) at hEntry
    change MvPolynomial.eval x (S (j i) (j k) - MvPolynomial.C z * (1 : Matrix J J (MvPolynomial E ℂ)) i k) =
      A x (j i) (j k) - z * (1 : Matrix J J ℂ) i k
    rw [map_sub, map_mul, hEntry, MvPolynomial.eval_C]
    by_cases h : i = k <;> simp [Matrix.one_apply, h]
  have hp : p ≠ 0 := by
    obtain ⟨x, hx⟩ := hDiag (fun _ ↦ z + 1)
    have hsub : (Matrix.diagonal (fun _ : Site W ℓ ↦ z + 1)).submatrix j j =
        (z + 1) • (1 : Matrix J J ℂ) := by
      ext i k
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, j.injective.eq_iff]
    intro hzero
    have he := hpEval x
    rw [hzero, map_zero, hx, hsub] at he
    change 0 = (((z + 1) • (1 : Matrix J J ℂ)) - z • 1).det at he
    rw [add_smul, one_smul, add_sub_cancel_left, Matrix.det_one] at he
    exact zero_ne_one he
  rw [A_meas.ae_map_iff]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) p hp] with x hx
  rw [hpEval] at hx
  exact hx

/-- A deterministic spectral point almost surely avoids all prescribed
principal submatrices of a periodic box. -/
theorem ae_ring_det_shift_submatrix_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    (hW : 0 < W) (j : J ↪ Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂matrixLaw W ℓ, (A.submatrix j j - z • (1 : Matrix J J ℂ)).det ≠ 0 :=
  ae_det_shift_submatrix_ne_zero hW (measurableEmbedding_assemble W ℓ)
    symbolicBandMatrix_map_eval diagonal_realizable j z

/-- The same fixed-parameter nonsingularity holds on an ordinary path. -/
theorem ae_open_det_shift_submatrix_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    (hW : 0 < W) (j : J ↪ Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, (A.submatrix j j - z • (1 : Matrix J J ℂ)).det ≠ 0 :=
  ae_det_shift_submatrix_ne_zero hW (measurableEmbedding_assembleOpen W ℓ)
    symbolicOpenMatrix_map_eval diagonal_realizable_open j z

end NHBandPoisson
