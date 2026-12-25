module

public import NHBandPoisson.CrossoverConeShearSpectralJet

/-! The two explicit eigenvalue branches account for the entire change
in the spectrum along a Cholesky shear through a diagonal point. -/

@[expose] public noncomputable section

open Filter Function Polynomial
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

/-- The indices fixed by the shear through the ordered pair `p`. -/
abbrev CrossoverConeShearComplement {k : ℕ} (p : FlagLowerEntry k) :=
  {i : Fin k // i ≠ p.1 ∧ i ≠ p.2.val}

private def coneShearBlockIndex {k : ℕ} (p : FlagLowerEntry k) :
    Fin 2 ⊕ CrossoverConeShearComplement p ≃ Fin k := by
  classical
  let f : Fin 2 → Fin k := ![p.1,p.2.val]
  have hf : Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (p.2.property.ne h).elim
    · exact (p.2.property.ne' h).elim
    · rfl
  have hRange (i : Fin k) : i ∉ Set.range f ↔ i ≠ p.1 ∧ i ≠ p.2.val := by
    constructor
    · intro h
      exact ⟨fun he ↦ h ⟨0,he.symm⟩, fun he ↦ h ⟨1,he.symm⟩⟩
    · rintro ⟨h₀,h₁⟩ ⟨a,ha⟩
      fin_cases a
      · exact h₀ ha.symm
      · exact h₁ ha.symm
  exact ((Equiv.ofInjective f hf).sumCongr (Equiv.subtypeEquivRight (fun i ↦ (hRange i).symm))).trans
    (Equiv.sumCompl (fun i ↦ i ∈ Set.range f))

private theorem coneShearBlockIndex_inl {k : ℕ} (p : FlagLowerEntry k) (i : Fin 2) :
    coneShearBlockIndex p (Sum.inl i) = ![p.1,p.2.val] i := rfl

private theorem coneShearBlockIndex_inr {k : ℕ} (p : FlagLowerEntry k) (i : CrossoverConeShearComplement p) :
    coneShearBlockIndex p (Sum.inr i) = i.val := rfl

set_option maxHeartbeats 1200000 in
theorem crossoverConeDiagonalShearGram_charpoly {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x)
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) :
    let a := Real.exp (x p.1)
    let b := Real.exp (x p.2.val)
    (crossoverConeDiagonalShearGram x p d t).charpoly =
      (X - C (crossoverConeShearLowerEigenvalue a b (t ^ 2) : ℂ)) *
      (X - C (crossoverConeShearUpperEigenvalue a b (t ^ 2) : ℂ)) *
      ∏ i : CrossoverConeShearComplement p, (X - C (Real.exp (x i.val) : ℂ)) := by
  intro a b
  let A := crossoverConeDiagonalShearGram x p d t
  let e := coneShearBlockIndex p
  let B := Matrix.reindex e.symm e.symm A
  have hB₁₁ : B.toBlocks₁₁ = crossoverConeCholeskyShearBlock a b (crossoverCholeskyShearAxisEntry d t) := by
    rw [← crossoverConeDiagonalShearGram_submatrix x p d t]
    ext i j
    simp only [B,Matrix.toBlocks₁₁,Matrix.reindex_apply,Equiv.symm_symm,Matrix.submatrix_apply,
      e,coneShearBlockIndex_inl]
    rfl
  have hB₂₁ : B.toBlocks₂₁ = 0 := by
    ext i j
    have hi₁ := i.property.1
    have hi₂ := i.property.2
    simp only [B,Matrix.toBlocks₂₁,Matrix.reindex_apply,Equiv.symm_symm,Matrix.submatrix_apply,
      e,coneShearBlockIndex_inl,coneShearBlockIndex_inr,A,crossoverConeDiagonalShearGram_apply,Matrix.zero_apply]
    fin_cases j <;> simp [Matrix.one_apply,Matrix.single,hi₁,hi₂,hi₁.symm,hi₂.symm]
  have hB₂₂ : B.toBlocks₂₂ = Matrix.diagonal (fun i : CrossoverConeShearComplement p ↦
      (Real.exp (x i.val) : ℂ)) := by
    ext i j
    have hi₁ := i.property.1
    have hi₂ := i.property.2
    have hj₁ := j.property.1
    have hj₂ := j.property.2
    have hEq : (i.val : Fin k) = j.val ↔ i = j := Subtype.ext_iff.symm
    simp only [B,Matrix.toBlocks₂₂,Matrix.reindex_apply,Equiv.symm_symm,Matrix.submatrix_apply,
      e,coneShearBlockIndex_inr,A,crossoverConeDiagonalShearGram_apply]
    by_cases h : i = j
    · subst j
      simp [-Complex.ofReal_exp,Matrix.single,hi₁.symm,hi₂.symm]
      rw [← Complex.ofReal_mul,← Real.exp_add,add_halves]
    · have h' := mt hEq.mp h
      simp [Matrix.single,h,h',hi₁.symm,hi₂.symm,hj₁.symm,hj₂.symm]
  have hFactor : B.charpoly =
      (crossoverConeCholeskyShearBlock a b (crossoverCholeskyShearAxisEntry d t)).charpoly *
        (Matrix.diagonal (fun i : CrossoverConeShearComplement p ↦ (Real.exp (x i.val) : ℂ))).charpoly := by
    rw [← Matrix.fromBlocks_toBlocks B,hB₁₁,hB₂₁,hB₂₂,Matrix.charpoly_fromBlocks_zero₂₁]
  change A.charpoly = _
  rw [← Matrix.charpoly_reindex e.symm A]
  change B.charpoly = _
  rw [hFactor,Matrix.charpoly_diagonal,
    crossoverConeCholeskyShearBlock_charpoly_factor (Real.exp_pos _) (Real.exp_lt_exp.mpr (hx p.2.property))]

end NHBandPoisson
