module

public import NHBandPoisson.ReferenceBondMass

/-! A feasible choice with a strictly positive transverse coefficient. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

/-- Diagonal row moments with strictly positive own entries have positive
mixed determinant, by selecting the own coordinate in each Gram row. -/
theorem determinantMoment_diagonal_pos {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (hd : ∀ i j, 0 ≤ d i j) (hdiag : ∀ i, 0 < d i i) :
    0 < (determinantMoment (fun i ↦ Matrix.diagonal (fun j ↦ (d i j : ℂ)))).re := by
  let A (i : I) : Matrix I I ℂ := Matrix.diagonal (fun j ↦ (Real.sqrt (d i j) : ℂ))
  have hA (i : I) : Matrix.diagonal (fun j ↦ (d i j : ℂ)) = A i * (A i)ᴴ := by
    simp only [A, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hd i j)]
  rw [show (fun i ↦ Matrix.diagonal (fun j ↦ (d i j : ℂ))) = _ from funext hA,
    determinantMoment_gram_re]
  let G (f : I → I) : Matrix I I ℂ := Matrix.of fun i j ↦ A i j (f i)
  change 0 < ∑ f : I → I, ‖(G f).det‖ ^ 2
  refine (show 0 < ‖(G id).det‖ ^ 2 from ?_).trans_le
    (Finset.single_le_sum (fun f _ ↦ sq_nonneg ‖(G f).det‖) (Finset.mem_univ id))
  have hG : G id = Matrix.diagonal (fun i ↦ (Real.sqrt (d i i) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [G, A]
    · simp [G, A, h, Ne.symm h]
  rw [hG, Matrix.det_diagonal, norm_prod]
  exact sq_pos_of_pos (Finset.prod_pos (fun i _ ↦ norm_pos_iff.mpr
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hdiag i)).ne')))

/-- Select no transverse shifts and the distinguished row of every block. -/
def canonicalAlignedMinorChoice (a : Fin W) (n : ℕ) : AlignedMinorChoice a n :=
  ⟨⟨∅, by simp [transverseDiagonalSubsets]⟩, ⟨survivingAmplitudeColumns a ∅, rfl⟩⟩

/-- Under the canonical choice, the selected row blocks enumerate the cycle. -/
noncomputable def canonicalChoiceBlockEquiv (a : Fin W) (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  (amplitudeChoiceRows a (canonicalAlignedMinorChoice a n)).trans
    (survivingAmplitudeEquiv a (canonicalAlignedMinorChoice a n).1.property).symm

theorem canonicalChoiceBlockEquiv_apply (a : Fin W) (n : ℕ) (i : Fin (n + 1)) :
    canonicalChoiceBlockEquiv a n i = amplitudeChoiceBlock a (canonicalAlignedMinorChoice a n) i := rfl

theorem re_transverseChoiceMoment_canonical_pos (a : Fin W) :
    0 < (transverseChoiceMoment a (canonicalAlignedMinorChoice a n)).re := by
  let s : Finset (Site W (n + 1)) := ∅
  let cols := survivingAmplitudeColumns a s
  let I := {i : {j : Site W (n + 1) // j ∉ s} // i ∉ cols}
  let g : Equiv.Perm I := assignmentComplEquiv cols cols rfl
  let U (i : I) := (transverseMinorMoments a s i.val).submatrix
    (fun j : I ↦ (g j).val) (fun j : I ↦ (g j).val)
  let d (i j : I) := if Adjacent i.val.val.1 j.val.val.1 then entryVariance W else 0
  have htrans (j : I) : j.val.val.2 ≠ a := by
    intro h
    exact j.property (by simp [cols, survivingAmplitudeColumns, h])
  have hU : (fun i : I ↦ (U i).submatrix g.symm g.symm) =
      fun i ↦ Matrix.diagonal (fun j ↦ (d i j : ℂ)) := by
    funext i
    ext j k
    by_cases hjk : j = k
    · subst k
      by_cases h : Adjacent i.val.val.1 j.val.val.1 <;> simp [U, transverseMinorMoments, d, htrans, h]
    · have hne : j.val ≠ k.val := fun he ↦ hjk (Subtype.ext he)
      simp [U, transverseMinorMoments, hjk, hne]
  change 0 < (determinantMoment U).re
  rw [← determinantMoment_permute_cols U g.symm, hU]
  apply determinantMoment_diagonal_pos
  · intro i j
    unfold d
    split_ifs
    · exact entryVariance_nonneg _
    · exact le_rfl
  · intro i
    have hW : 0 < (W : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
    simp only [d, Adjacent, true_or, ite_true, entryVariance_eq_inv_three_width]
    positivity

theorem alignedReferenceTermCoefficient_canonical_pos (a : Fin W) (r : Fin (n + 1)) (z : ℂ) :
    0 < alignedReferenceTermCoefficient a (canonicalAlignedMinorChoice a n) r z := by
  let c := canonicalAlignedMinorChoice a n
  have hweight : 0 < alignedChoiceWeight a c z := by
    simpa [alignedChoiceWeight, c, canonicalAlignedMinorChoice] using
      (re_transverseChoiceMoment_canonical_pos (n := n) a)
  have hν : 0 < alignedAmplitudeMultiplier c.1.val (amplitudeChoiceBlock a c r) :=
    (by norm_num : (0 : ℝ) < 3).trans_le (three_le_alignedAmplitudeMultiplier a c.1.property _)
  have hW : 0 < (W : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hτ : 0 < entryVariance W := by rw [entryVariance_eq_inv_three_width]; positivity
  change 0 < alignedReferenceTermCoefficient a c r z
  unfold alignedReferenceTermCoefficient
  dsimp only
  apply mul_pos (mul_pos (mul_pos hweight (pow_pos hτ _)) hν)
  exact Finset.prod_pos fun k _ ↦ by exact_mod_cast Nat.factorial_pos _

/-- Delete the spectral row at vertex zero and the bond entering it. Each
remaining edge can be assigned to its right endpoint. -/
theorem exists_canonical_deletedBondMatching (a : Fin W) (n : ℕ) :
    ∃ r : Fin (n + 1), ∃ σ : Equiv.Perm (Fin n),
      DeletedBondMatching (amplitudeChoiceBlock a (canonicalAlignedMinorChoice a n) ∘ r.succAbove)
        (Fin.last n) σ := by
  let E := canonicalChoiceBlockEquiv a n
  let r := E.symm 0
  have hE : E r = 0 := E.apply_symm_apply 0
  let e : {i : Fin (n + 1) // i ≠ r} ≃ {i : Fin (n + 1) // i ≠ 0} :=
    E.subtypeEquiv (fun i ↦ by simp only [← hE, ne_eq, E.injective.eq_iff])
  let σ : Equiv.Perm (Fin n) :=
    (finSuccAboveEquiv r).trans (e.trans (finSuccAboveEquiv (0 : Fin (n + 1))).symm)
  refine ⟨r, σ, fun i ↦ Or.inr ?_⟩
  have h := congrArg Subtype.val ((finSuccAboveEquiv (0 : Fin (n + 1))).apply_symm_apply
    (e (finSuccAboveEquiv r i)))
  have h' : (σ i).succ = E (r.succAbove i) := by
    simpa only [σ, e, Equiv.trans_apply, Equiv.subtypeEquiv_apply, finSuccAboveEquiv_apply,
      Fin.succAbove_zero] using h
  rw [Fin.succAbove_last, show finRotate (n + 1) (σ i).castSucc = (σ i).succ from finRotate_of_lt (σ i).isLt,
    h']
  rfl

end NHBandPoisson
