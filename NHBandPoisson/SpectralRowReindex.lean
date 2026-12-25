module

public import NHBandPoisson.BoxUnmarkedSpectralDensity
public import NHBandPoisson.RingBlockRotation

/-! The spectral mark of a row transforms with the site permutation
whenever the permutation preserves the entry support. -/

@[expose] public section

open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem charpoly_submatrix_siteEquiv (A : BandMatrix W ℓ) (e : Site W ℓ ≃ Site W ℓ) :
    (A.submatrix e e).charpoly=A.charpoly :=
  Matrix.charpoly_reindex e.symm A

theorem spectralResidueProjector_submatrix_siteEquiv
    (A : BandMatrix W ℓ) (e : Site W ℓ ≃ Site W ℓ) (z : ℂ) :
    spectralResidueProjector (A.submatrix e e) z=(spectralResidueProjector A z).submatrix e e := by
  have h : (z • (1:BandMatrix W ℓ)-A).submatrix e e=z • 1-A.submatrix e e := by
    ext i j
    simp [Matrix.one_apply,e.injective.eq_iff]
  rw [spectralResidueProjector,spectralResidueProjector,charpoly_submatrix_siteEquiv,
    ← h,Matrix.adjugate_submatrix_equiv_self]
  rfl

theorem principalMinor_charpoly_submatrix_siteEquiv (A : BandMatrix W ℓ) (e : Site W ℓ ≃ Site W ℓ)
    (i : Site W ℓ) :
    (principalMinor (A.submatrix e e) i).charpoly=(principalMinor A (e i)).charpoly := by
  let f : DeletedSite i ≃ DeletedSite (e i) :=
    e.subtypeEquiv (fun j ↦ not_congr e.injective.eq_iff.symm)
  have h : principalMinor (A.submatrix e e) i = (principalMinor A (e i)).submatrix f f := rfl
  rw [h]
  exact Matrix.charpoly_reindex f.symm (principalMinor A (e i))

theorem boxSpectralRegularSet_submatrix_siteEquiv (A : BandMatrix W ℓ)
    (e : Site W ℓ ≃ Site W ℓ) (z : ℂ) (h : (z,A)∈boxSpectralRegularSet W ℓ) :
    (z,A.submatrix e e)∈boxSpectralRegularSet W ℓ := by
  have hS : A.charpoly.Separable := h.1
  have hRoot : A.charpoly.IsRoot z := h.2.1
  have hM (i : Site W ℓ) : (principalMinor A i).charpoly.eval z≠0 := h.2.2 i
  refine ⟨?_,?_,fun i ↦ ?_⟩
  · rwa [charpoly_submatrix_siteEquiv]
  · rwa [charpoly_submatrix_siteEquiv]
  · rw [principalMinor_charpoly_submatrix_siteEquiv]
    exact hM _

theorem gaussianRowSpectralMark_eq_columnProjectorMass
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W)
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hz : A.charpoly.IsRoot z) (hM : (principalMinor (shiftedBandMatrix A z) i).det≠0) :
    gaussianRowSpectralMark W A z i (Function.Embedding.subtype (fun j ↦ R i.1 j.1)) =
      ENNReal.ofReal ((∑ j : AdjacentRowColumns R i, ‖spectralResidueProjector A z j.val i‖^2)/(3*(W:ℝ))) := by
  let e : AdjacentRowColumns R i ↪ Site W ℓ :=
    Function.Embedding.subtype (fun j : Site W ℓ ↦ R i.1 j.1)
  let P := spectralResidueProjector A z
  have h : (∑ j : AdjacentRowColumns R i, ‖P j.val i‖^2)=
      ‖P i i‖^2*∑ j : AdjacentRowColumns R i, ‖pinnedRowCandidate A z i j.val‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he : P j.val i=P i i*pinnedRowCandidate A z i j.val :=
      spectralResidueProjector_entry_eq_pinnedColumn A hz i j.val i hM
    rw [he,norm_mul,mul_pow]
  change gaussianRowSpectralMark W A z i e =
    ENNReal.ofReal ((∑ j : AdjacentRowColumns R i, ‖P j.val i‖^2)/(3*(W:ℝ)))
  rw [gaussianRowSpectralMark,pinDiagonalResidueWeight_eq_projector,
    gaussianRowSpectralVariance_eq_rowNorm_sq hW,gaussianRowNorm_sq,← ENNReal.ofReal_mul (sq_nonneg _),h]
  change ENNReal.ofReal (‖P i i‖^2*((∑ j : AdjacentRowColumns R i, ‖pinnedRowCandidate A z i j.val‖^2)/(3*(W:ℝ))))=_
  rw [mul_div_assoc]

theorem gaussianRowSpectralMark_submatrix_siteEquiv
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W)
    (A : BandMatrix W ℓ) (e : Site W ℓ ≃ Site W ℓ) (z : ℂ) (i : Site W ℓ)
    (he : ∀ x y, R (e x).1 (e y).1 ↔ R x.1 y.1)
    (h : (z,A)∈boxSpectralRegularSet W ℓ) :
    gaussianRowSpectralMark W (A.submatrix e e) z i (Function.Embedding.subtype (fun j ↦ R i.1 j.1)) =
      gaussianRowSpectralMark W A z (e i) (Function.Embedding.subtype (fun j ↦ R (e i).1 j.1)) := by
  let B := A.submatrix e e
  let f : AdjacentRowColumns R i ≃ AdjacentRowColumns R (e i) :=
    e.subtypeEquiv (fun j ↦ (he i j).symm)
  have hB : (z,B)∈boxSpectralRegularSet W ℓ := boxSpectralRegularSet_submatrix_siteEquiv A e z h
  have hM : (principalMinor (shiftedBandMatrix A z) (e i)).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff A (e i) z).mp (h.2.2 (e i))
  have hM' : (principalMinor (shiftedBandMatrix B z) i).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff B i z).mp (hB.2.2 i)
  rw [gaussianRowSpectralMark_eq_columnProjectorMass R hW _ z i hB.2.1 hM',
    gaussianRowSpectralMark_eq_columnProjectorMass R hW A z (e i) h.2.1 hM]
  change ENNReal.ofReal ((∑ j : AdjacentRowColumns R i, ‖spectralResidueProjector B z j.val i‖^2)/(3*(W:ℝ)))=_
  rw [show spectralResidueProjector B z=(spectralResidueProjector A z).submatrix e e from
    spectralResidueProjector_submatrix_siteEquiv A e z]
  apply congrArg (fun x : ℝ ↦ ENNReal.ofReal (x/(3*(W:ℝ))))
  exact f.sum_comp (fun j ↦ ‖spectralResidueProjector A z j.val (e i)‖^2)

theorem boxTotalSpectralMark_submatrix_siteEquiv (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (A : BandMatrix W ℓ) (e : Site W ℓ ≃ Site W ℓ) (z : ℂ)
    (he : ∀ x y, R (e x).1 (e y).1 ↔ R x.1 y.1) (h : (z,A)∈boxSpectralRegularSet W ℓ) :
    boxTotalSpectralMark R (A.submatrix e e) z=boxTotalSpectralMark R A z := by
  let F (i : Site W ℓ) := gaussianRowSpectralMark W A z i (Function.Embedding.subtype
    (fun j : Site W ℓ ↦ R i.1 j.1))
  refine (Finset.sum_congr rfl (fun i _ ↦ gaussianRowSpectralMark_submatrix_siteEquiv R hW A e z i he h)).trans ?_
  exact e.sum_comp F

end NHBandPoisson
