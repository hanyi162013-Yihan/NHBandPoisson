module

public import NHBandPoisson.PinnedResidueProduct
public import NHBandPoisson.NormalizedPinnedOuterProduct
public import NHBandPoisson.GaussianRowWeightStability
public import NHBandPoisson.GaussianPinnedLeftCandidate

/-! The reciprocal of the total spectral mark is the squared trace of
the normalized active outer product, multiplied by the Gaussian variance factor. -/

@[expose] public section

open scoped Matrix ENNReal BigOperators Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem norm_sq_activePinnedOuterProduct (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (l r : BandVector W ℓ) :
    ‖activePinnedOuterProduct R l r‖^2 =
      ∑ i : Site W ℓ, ‖l i‖^2*∑ j : AdjacentRowColumns R i, ‖r j.val‖^2 := by
  rw [frobenius_norm_sq_eq_matrixSquareMass, matrixSquareMass, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  let f (j : Site W ℓ) := ‖l i‖^2*‖r j‖^2
  calc
    _ = ∑ j : Site W ℓ, if R i.1 j.1 then f j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : R i.1 j.1 <;> simp [f,activePinnedOuterProduct,h,mul_pow]
    _ = ∑ j ∈ Finset.univ.filter (fun j : Site W ℓ ↦ R i.1 j.1), f j := by
      rw [Finset.sum_filter]
    _ = _ := by
      symm
      simpa [f] using (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : Site W ℓ ↦ R i.1 j.1) f)

theorem trace_activePinnedOuterProduct (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hR : ∀ i, R i i) (l r : BandVector W ℓ) :
    Matrix.trace (activePinnedOuterProduct R l r)=∑ i, r i*l i := by
  simp only [Matrix.trace,Matrix.diag,activePinnedOuterProduct,ite_eq_left (hR _)]
  exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)

noncomputable def boxTotalSpectralMark (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) : ℝ≥0∞ :=
  ∑ i : Site W ℓ, gaussianRowSpectralMark W A z i (Function.Embedding.subtype (fun j ↦ R i.1 j.1))

theorem gaussianRowSpectralMark_eq_pinnedMass (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (A : BandMatrix W ℓ) {z : ℂ} (hSep : A.charpoly.Separable) (hz : A.charpoly.IsRoot z)
    (a i : Site W ℓ) (ha : (principalMinor (shiftedBandMatrix A z) a).det≠0)
    (hi : (principalMinor (shiftedBandMatrix A z) i).det≠0) :
    let r := pinnedRowCandidate A z a
    let l := pinnedRowCandidate Aᵀ z a
    let s := ∑ j, r j*l j
    gaussianRowSpectralMark W A z i (Function.Embedding.subtype (fun j ↦ R i.1 j.1)) =
      ENNReal.ofReal ((‖l i‖^2*∑ j : AdjacentRowColumns R i, ‖r j.val‖^2) / (3*(W:ℝ)*‖s‖^2)) := by
  let r := pinnedRowCandidate A z a
  let l := pinnedRowCandidate Aᵀ z a
  let v := pinnedRowCandidate A z i
  let s := ∑ j, r j*l j
  let e : AdjacentRowColumns R i ↪ Site W ℓ := Function.Embedding.subtype (fun j : Site W ℓ ↦ R i.1 j.1)
  let C := 3*(W:ℝ)
  have hRepin (j : Site W ℓ) : r j=v j*r i := (pinnedRowCandidate_repin A hSep hz a i ha hi j).symm
  have hD : spectralResidueProjector A z i i=r i*l i/s :=
    spectralResidueProjector_entry_eq_pinnedProduct_div A hSep hz a i i ha
  change gaussianRowSpectralMark W A z i e =
    ENNReal.ofReal ((‖l i‖^2*∑ j : AdjacentRowColumns R i, ‖r j.val‖^2)/(C*‖s‖^2))
  rw [gaussianRowSpectralMark,pinDiagonalResidueWeight_eq_projector,
    ← ENNReal.ofReal_mul (sq_nonneg _),gaussianRowSpectralVariance_eq_rowNorm_sq hW,hD]
  apply congrArg ENNReal.ofReal
  rw [gaussianRowNorm_sq]
  change ‖r i*l i/s‖^2*((∑ j : AdjacentRowColumns R i, ‖v j.val‖^2)/C)=
    (‖l i‖^2*∑ j : AdjacentRowColumns R i, ‖r j.val‖^2)/(C*‖s‖^2)
  have hSum : (∑ j : AdjacentRowColumns R i, ‖r j.val‖^2) =
      (∑ j : AdjacentRowColumns R i, ‖v j.val‖^2)*‖r i‖^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hRepin j.val,norm_mul,mul_pow]
  rw [hSum]
  rw [norm_div,norm_mul,div_pow,mul_pow]
  ring

theorem boxTotalSpectralMark_eq_pinnedMass (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (A : BandMatrix W ℓ) {z : ℂ} (hSep : A.charpoly.Separable) (hz : A.charpoly.IsRoot z)
    (a : Site W ℓ) (hM : ∀ i, (principalMinor (shiftedBandMatrix A z) i).det≠0) :
    let r := pinnedRowCandidate A z a
    let l := pinnedRowCandidate Aᵀ z a
    boxTotalSpectralMark R A z =
      ENNReal.ofReal (‖activePinnedOuterProduct R l r‖^2/(3*(W:ℝ)*‖∑ i, r i*l i‖^2)) := by
  dsimp only
  unfold boxTotalSpectralMark
  simp_rw [gaussianRowSpectralMark_eq_pinnedMass R hW A hSep hz a _ (hM a) (hM _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    norm_sq_activePinnedOuterProduct,Finset.sum_div]

theorem inv_boxTotalSpectralMark_eq_normalizedTrace (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hR : ∀ i, R i i) (A : BandMatrix W ℓ) {z : ℂ}
    (hSep : A.charpoly.Separable) (hz : A.charpoly.IsRoot z)
    (a : Site W ℓ) (hM : ∀ i, (principalMinor (shiftedBandMatrix A z) i).det≠0) :
    let r := pinnedRowCandidate A z a
    let l := pinnedRowCandidate Aᵀ z a
    (boxTotalSpectralMark R A z)⁻¹ =
      ENNReal.ofReal (3*(W:ℝ)*‖Matrix.trace (normalizedPinnedOuterProduct R l r)‖^2) := by
  let r := pinnedRowCandidate A z a
  let l := pinnedRowCandidate Aᵀ z a
  let B := activePinnedOuterProduct R l r
  let s : ℂ := ∑ j, r j*l j
  have hB : 0<‖B‖ := zero_lt_one.trans_le
    (one_le_norm_activePinnedOuterProduct R l r a (hR _) (pinnedRowCandidate_at_pin ..) (pinnedRowCandidate_at_pin ..))
  have hD : spectralResidueProjector A z a a=r a*l a/s :=
    spectralResidueProjector_entry_eq_pinnedProduct_div A hSep hz a a a (hM a)
  have hs : s≠0 := fun he ↦ spectralResidueProjector_diag_ne_zero A hSep hz a (hM a) (by rw [hD,he,div_zero])
  change (boxTotalSpectralMark R A z)⁻¹=ENNReal.ofReal (3*(W:ℝ)*‖Matrix.trace (normalizeByNorm B)‖^2)
  rw [boxTotalSpectralMark_eq_pinnedMass R hW A hSep hz a hM]
  change (ENNReal.ofReal (‖B‖^2/(3*(W:ℝ)*‖s‖^2)))⁻¹=_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0<‖B‖^2/(3*(W:ℝ)*‖s‖^2)),
    normalizeByNorm,Matrix.trace_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    show B.trace=s from trace_activePinnedOuterProduct R hR l r]
  congr 1
  rw [inv_div,mul_pow,inv_pow,div_eq_mul_inv]
  ring

end NHBandPoisson
