module

public import NHBandPoisson.KernelPathWitness
public import NHBandPoisson.BoxResolventMoments

/-! Generic nonzero coordinates of the open kernel line at a fixed parameter. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

private noncomputable def pinnedColumnCofactor {R : Type*} [CommRing R]
    (M : Matrix (Site W ℓ) (Site W ℓ) R) (i : Site W ℓ) (j : DeletedSite i) : R :=
  let B := M.submatrix Subtype.val Subtype.val
  (B.adjugate *ᵥ fun k : DeletedSite i ↦ M k.val i) j

private theorem pinnedColumnCofactor_map {R S : Type*} [CommRing R] [CommRing S]
    (M : Matrix (Site W ℓ) (Site W ℓ) R) (f : R →+* S) (i : Site W ℓ) (j : DeletedSite i) :
    f (pinnedColumnCofactor M i j) = pinnedColumnCofactor (M.map f) i j := by
  let B : Matrix (DeletedSite i) (DeletedSite i) R := M.submatrix Subtype.val Subtype.val
  have hB : (M.map f).submatrix (Subtype.val : DeletedSite i → Site W ℓ) Subtype.val = B.map f := rfl
  unfold pinnedColumnCofactor
  rw [hB]
  change f ((B.adjugate *ᵥ fun k : DeletedSite i ↦ M k.val i) j) =
    ((f.mapMatrix B).adjugate *ᵥ fun k : DeletedSite i ↦ f (M k.val i)) j
  rw [← f.map_adjugate B]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rfl

private theorem pinnedRowCandidate_ne_zero_iff_cofactor (A : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) (j : DeletedSite i)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    pinnedRowCandidate A z i j.val ≠ 0 ↔ pinnedColumnCofactor (shiftedBandMatrix A z) i j ≠ 0 := by
  let M := shiftedBandMatrix A z
  let B := principalMinor M i
  let c (k : DeletedSite i) := M k.val i
  have he : pinnedRowCandidate A z i j.val = -((B⁻¹ *ᵥ c) j) := by
    change ((Pi.single i 1 + extendAtZero i (-(B⁻¹ *ᵥ c))) : BandVector W ℓ) j.val = _
    rw [Pi.add_apply, Pi.single_eq_of_ne j.property, extendAtZero_at_retained, zero_add, Pi.neg_apply]
  rw [he, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    neg_ne_zero, mul_ne_zero_iff]
  exact and_iff_right (inv_ne_zero hB)

/-- At fixed spectral parameter, almost every open box has a pinned kernel
candidate with every coordinate nonzero when a final-block row is omitted. -/
theorem ae_openPinnedRowCandidate_coords_ne_zero {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W) :
    ∀ᵐ A ∂openMatrixLaw W (n+1), ∀ j,
      pinnedRowCandidate A z (Fin.last n,a) j ≠ 0 := by
  let i : Site W (n+1) := (Fin.last n,a)
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  have hMinor := ae_openShiftedPrincipalMinor_ne_zero hW z i
  rw [openMatrixLaw, (measurableEmbedding_assembleOpen W (n+1)).ae_map_iff] at hMinor ⊢
  rw [ae_all_iff]
  intro j
  by_cases hj : j = i
  · subst j
    exact ae_of_all _ fun _ ↦ by simp [i]
  · let k : DeletedSite i := ⟨j,hj⟩
    let M := symbolicOpenMatrix W (n+1) -
      (MvPolynomial.C z : MvPolynomial (OpenDirectedEntry W (n+1)) ℂ) • 1
    let p := pinnedColumnCofactor M i k
    have hM (x : OpenDirectedEntry W (n+1) → ℂ) :
        M.map (MvPolynomial.eval x) = shiftedBandMatrix (assembleOpen x) z := by
      ext r s
      have he := congrArg (fun G : BandMatrix W (n+1) ↦ G r s) (symbolicOpenMatrix_map_eval x)
      change MvPolynomial.eval x (symbolicOpenMatrix W (n+1) r s) = assembleOpen x r s at he
      simp only [M, shiftedBandMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, map_sub, map_mul, MvPolynomial.eval_C, he]
      by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    have hEval (x : OpenDirectedEntry W (n+1) → ℂ) :
        MvPolynomial.eval x p = pinnedColumnCofactor (shiftedBandMatrix (assembleOpen x) z) i k := by
      unfold p
      rw [pinnedColumnCofactor_map, hM]
    have hp : p ≠ 0 := by
      obtain ⟨x,hx,hv⟩ := exists_openKernelWitness (n := n) a z
      have hc := (pinnedRowCandidate_ne_zero_iff_cofactor _ z i k hx).mp
        (by rw [show pinnedRowCandidate (assembleOpen x) z i = fun _ ↦ 1 from hv]; exact one_ne_zero)
      intro hp0
      rw [← hEval, hp0, map_zero] at hc
      exact hc rfl
    filter_upwards [ae_eval_ne_zero_pi (entryLaw W) p hp,hMinor] with x hx hm
    exact (pinnedRowCandidate_ne_zero_iff_cofactor _ z i k hm).mpr (by rwa [← hEval])

end NHBandPoisson
