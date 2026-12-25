module

public import NHBandPoisson.OpenBondCutIdentity
public import NHBandPoisson.BoxScalarDiagonalMoment

/-! The open cut identity in the ambient coordinates of the original
interval. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ p q : ℕ}

theorem boxIntervalBlockEmbedding_startZero_full (i : Fin ℓ) :
    boxIntervalBlockEmbedding 0 (by simp : 0+ℓ≤ℓ) i=i := by
  apply Fin.ext
  exact Nat.zero_add i.val

theorem boxIntervalSiteEmbedding_startZero_full (W ℓ : ℕ) :
    boxIntervalSiteEmbedding W 0 (by simp : 0+ℓ≤ℓ)=Function.Embedding.refl (Site W ℓ) := by
  apply Function.Embedding.ext
  intro i
  change ((boxIntervalBlockEmbedding 0 (by simp : 0+ℓ≤ℓ) i.1,i.2) : Site W ℓ)=i
  exact Prod.ext (boxIntervalBlockEmbedding_startZero_full i.1) rfl

theorem shiftedPrincipalSubmatrix_full (A : BandMatrix W ℓ) (z : ℂ) :
    shiftedPrincipalSubmatrix (boxIntervalSiteEmbedding W 0 (by simp : 0+ℓ≤ℓ)) z A=shiftedBandMatrix A z := by
  rw [boxIntervalSiteEmbedding_startZero_full]
  rfl

theorem extractBlock_inv_openCut_step_interval (hPQ : (p+1)+(q+1)=ℓ)
    (A : BandMatrix W ℓ) (hA : openPathSupportedMatrix A) (hM : A.det≠0)
    (hL : (A.submatrix (boxIntervalSiteEmbedding W 0 (show 0+(p+1)≤ℓ by omega))
      (boxIntervalSiteEmbedding W 0 (show 0+(p+1)≤ℓ by omega))).det≠0)
    (i : Fin (p+1)) (j : Fin (q+1)) :
    let eL := boxIntervalBlockEmbedding 0 (show 0+(p+1)≤ℓ by omega)
    let eR := boxIntervalBlockEmbedding (p+1) hPQ.le
    let A₁ := A.submatrix (boxIntervalSiteEmbedding W 0 (show 0+(p+1)≤ℓ by omega))
      (boxIntervalSiteEmbedding W 0 (show 0+(p+1)≤ℓ by omega))
    extractBlock A⁻¹ (eL i) (eR j) =
      -(extractBlock A₁⁻¹ i (Fin.last p) * extractBlock A (eL (Fin.last p)) (eR 0) *
        extractBlock A⁻¹ (eR 0) (eR j)) := by
  subst ℓ
  intro eL eR A₁
  have h0 (b : Fin (p+1)) : eL b=b.castAdd (q+1) := by
    apply Fin.ext
    exact Nat.zero_add b.val
  have h1 (b : Fin (q+1)) : eR b=b.natAdd (p+1) := by
    apply Fin.ext
    rfl
  have h2 : A₁=openCutLeftMatrix (p := p+1) (q := q+1) A := by
    ext u v
    exact congrArg₂ A (Prod.ext (h0 u.1) rfl) (Prod.ext (h0 v.1) rfl)
  rw [h0,h0,h1,h1,h2]
  change A₁.det≠0 at hL
  rw [h2] at hL
  exact extractBlock_inv_openCut_step A hA hM hL i j

end NHBandPoisson
