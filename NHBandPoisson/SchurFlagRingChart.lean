module

public import NHBandPoisson.SchurFlagRingFullRank
public import NHBandPoisson.SchurFlagChartCompleteness

/-! For the Gaussian ring, one affine chart in consecutive site order
contains every ordered flag on the same full-measure set. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}

def schurFlagFinIndex (h : k+m = n+1) : (Fin k ⊕ Fin m) ≃ Fin (n+1) :=
  (finSumFinEquiv : (Fin k ⊕ Fin m) ≃ Fin (k+m)).trans (finCongr h)

@[simp] theorem schurFlagFinIndex_inl_val (h : k+m = n+1) (i : Fin k) :
    (schurFlagFinIndex h (.inl i)).val = i.val := rfl

private theorem schurFlagAdjugateFrame_submatrix_equiv {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I I ℂ) (d : J ≃ I) (w : J) (z : Fin k → ℂ) :
    schurFlagAdjugateFrame (M.submatrix d d) w z =
      (schurFlagAdjugateFrame M (d w) z).submatrix d id := by
  ext i j
  have he : (z j • 1 - M).submatrix d d =
      z j • 1 - M.submatrix d d := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.sub_apply,h,d.injective.eq_iff]
  change (z j • 1 - M.submatrix d d).adjugate i w = (z j • 1 - M).adjugate (d i) (d w)
  rw [← he,Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply]

/-- Every ordered subset has exactly one invariant flag with a normalized
Schur frame in the consecutive coordinate chart, almost surely. -/
theorem ae_ringSchurChart_existsUnique_of_ordered_roots
    (h : L * W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W) :
    ∀ᵐ X ∂matrixLaw W L,
      let Q := X.submatrix (schurRingSiteIndex h).symm (schurRingSiteIndex h).symm
      let M := Q.submatrix (schurFlagFinIndex hkm) (schurFlagFinIndex hkm)
      ∀ (z : Fin (n+1) → ℂ), Function.Injective z →
        Finset.univ.val.map z = Q.charpoly.roots → ∀ e : Fin k ↪ Fin (n+1),
          ∃! x : SchurFlagChartCoordinates k m,
            M * schurFlagLocalFrame x = schurFlagLocalFrame x * schurFlagUpperDirection k m x ∧
              ∀ j, schurFlagUpperDirection k m x j j = z (e j) := by
  filter_upwards [ae_charpoly_separable (ℓ := L) hW,
    ae_ringSchurAdjugateMinors_ne_zero_allRanks h hW] with X hS hMinors
  intro Q M z hz hzQ e
  let d := schurFlagFinIndex hkm
  let w := d.symm (Fin.last n)
  have hQ : Q.charpoly = X.charpoly := Matrix.charpoly_reindex (schurRingSiteIndex h) X
  have hM : M.charpoly = Q.charpoly := Matrix.charpoly_reindex d.symm Q
  have hMS : M.charpoly.Separable := (hM.trans hQ).symm ▸ hS
  have hRoot (j : Fin k) : M.charpoly.IsRoot (z (e j)) := by
    apply (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp
    rw [hM,← hzQ]
    exact Multiset.mem_map.mpr ⟨e j,by simp,rfl⟩
  have hL : 0 < L := by
    by_contra h0
    have hz : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz,Nat.zero_mul] at h
    omega
  have hLead (j : Fin k) : (flagLeadingMinor (schurFlagAdjugateFrame M w (z ∘ e)) j).det ≠ 0 := by
    let jj : j.val+1 ≤ W := (Nat.succ_le_of_lt j.isLt).trans hk
    let t := (flagPrefixIndex j).trans e
    have hEq : flagLeadingMinor (schurFlagAdjugateFrame M w (z ∘ e)) j =
        schurFlagAdjugateMinor Q (Fin.last n) (schurRingPivotBlock h jj ⟨0,hL⟩) (z ∘ t) := by
      have hm : M = Q.submatrix d d := rfl
      rw [hm,schurFlagAdjugateFrame_submatrix_equiv,show d w = Fin.last n from d.apply_symm_apply _]
      ext a b
      have he : d (Sum.inl (flagPrefixIndex j a)) = schurRingPivotBlock h jj ⟨0,hL⟩ a := by
        apply Fin.ext
        rw [show (d (Sum.inl (flagPrefixIndex j a))).val = a.val from rfl]
        change a.val = a.val + W*0
        simp
      change ((z (e (flagPrefixIndex j b))) • 1 - Q).adjugate
        (d (Sum.inl (flagPrefixIndex j a))) (Fin.last n) =
        ((z (e (flagPrefixIndex j b))) • 1 - Q).adjugate
          (schurRingPivotBlock h jj ⟨0,hL⟩ a) (Fin.last n)
      rw [he]
    rw [hEq]
    exact hMinors (j.val+1) jj z hzQ ⟨0,hL⟩ t
  exact existsUnique_schurFlagChartCoordinates_of_ordered_roots M hMS w (z ∘ e)
    (hz.comp e.injective) hRoot hLead

end NHBandPoisson
