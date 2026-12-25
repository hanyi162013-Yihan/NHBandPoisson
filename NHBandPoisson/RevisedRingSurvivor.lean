module

public import NHBandPoisson.RevisedRingSiteForm
public import NHBandPoisson.AlignedCompensatedMoment
public import NHBandPoisson.DeterminantReindex

/-! Reindexing the unforced sites into one distinguished coordinate per
block and all remaining transverse coordinates. The two margins in (C.5)
differ by precisely one. -/

@[expose] public noncomputable section

open Matrix Finset
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} (a : Fin W) {s : Finset (Site W n)}

abbrev Survivors (s : Finset (Site W n)) := {r : Site W n // r ∉ s}
abbrev Transverse (a : Fin W) (s : Finset (Site W n)) :=
  {r : Survivors s // r ∉ survivingAmplitudeColumns a s}

def colLabel (a : Fin W) (s : Finset (Site W n)) (j : Transverse a s) : Fin n :=
  j.val.val.1

def rowLabel (a : Fin W) (s : Finset (Site W n)) : Fin n ⊕ Transverse a s → Fin n :=
  Sum.elim id (colLabel a s)

def slotEquiv (hs : s ∈ transverseDiagonalSubsets a) : Fin n ⊕ Transverse a s ≃ Survivors s :=
  (Equiv.sumCongr (survivingAmplitudeEquiv a hs) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun r : Survivors s ↦ r ∈ survivingAmplitudeColumns a s))

theorem slot_label (hs : s ∈ transverseDiagonalSubsets a) (i : Fin n ⊕ Transverse a s) :
    (slotEquiv a hs i).val.1 = rowLabel a s i := by cases i <;> rfl

theorem slot_rows (hs : s ∈ transverseDiagonalSubsets a) (i : Fin n) :
    rowDegree (rowLabel a s) i = (survivingBlockRows s i).card := by
  rw [rowDegree_apply, ← Fintype.card_coe]
  refine Fintype.card_congr ((slotEquiv a hs).subtypeEquiv ?_)
  intro r
  simp [survivingBlockRows,slot_label]

theorem slot_columns (hs : s ∈ transverseDiagonalSubsets a) (i : Fin n) :
    rowDegree (colLabel a s) i = (survivingBlockRows s i).card-1 := by
  have h := slot_rows a hs i
  unfold rowDegree at *
  rw [Fintype.sum_sum_type,Finsupp.add_apply] at h
  have h₁ : (∑ j : Fin n, Finsupp.single j (1:ℕ)) i = 1 := by
    simp [Finsupp.finsetSum_apply,Finsupp.single_apply]
  change (∑ j : Fin n, Finsupp.single j (1:ℕ)) i +
      (∑ j : Transverse a s, Finsupp.single (colLabel a s j) (1:ℕ)) i = _ at h
  rw [h₁] at h
  omega

theorem transverse_not_center (j : Transverse a s) : j.val.val.2 ≠ a := by
  simpa [survivingAmplitudeColumns] using j.property

theorem spread_cross (b : Fin n) (z : ℂ) (μ : Fin n → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1)
    (r x y : Survivors s) (hxy : ¬(x.val.2=a ↔ y.val.2=a)) :
    spreadAlignedMoments b a z μ s r x y=0 := by
  have hCov : centeredAlignedRowMoment b a z μ r.val x.val y.val=0 := by
    have hne : x.val≠y.val := fun he ↦ hxy (he ▸ Iff.rfl)
    rw [centeredAlignedRowMoment_projection b a z μ hμ hb]
    by_cases hx : x.val.2=a
    · have hy : y.val.2≠a := fun h ↦ hxy (iff_of_true hx h)
      simp [alignedVector,hy,hne]
    · simp [alignedVector,hx,hne]
  have hMean (p : Site W n) (hp : p.2≠a) : scaledAlignedMean b a z μ (r.val.1,a) p=0 := by
    have h : (r.val.1,a)≠p := fun e ↦ hp (congrArg Prod.snd e.symm)
    simp [scaledAlignedMean,jacobianRowMean_aligned_transverse b a z μ hb (r.val.1,a) p hp,h]
  dsimp only [spreadAlignedMoments,Matrix.add_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply]
  rw [hCov,zero_add]
  by_cases hx : x.val.2=a
  · have hy : y.val.2≠a := fun h ↦ hxy (iff_of_true hx h)
    rw [hMean _ hy,map_zero,mul_zero,smul_zero]
  · rw [hMean _ hx,zero_mul,smul_zero]

theorem spread_transverse (b : Fin n) (z : ℂ) (μ : Fin n → ℝ)
    (hμ : ∀ k, 0<μ k) (hb : μ b=1) (r : Survivors s) (i j : Transverse a s) :
    spreadAlignedMoments b a z μ s r i.val j.val =
      (entryVariance W : ℂ) *
        Complex.ofReal (transverseForms Adjacent (colLabel a s) r.val.1 i j) := by
  have h := congrArg (fun M ↦ M i.val j.val) (transverseMask_spreadAlignedMoments_eq b a z μ hμ hb s r)
  simp only [maskMoment,Matrix.of_apply,mem_compl,i.property,j.property,not_false_eq_true,
    and_self,ite_true,transverseMinorMoments] at h
  rw [h]
  by_cases hij : i=j
  · subst j
    by_cases he : Adjacent r.val.1 i.val.val.1 <;>
      simp [transverseForms,colLabel,he,transverse_not_center a i]
  · have hne : i.val ≠ j.val := fun he ↦ hij (Subtype.ext he)
    simp [transverseForms,hij,hne]

end NHBandPoisson.RevisedRing
