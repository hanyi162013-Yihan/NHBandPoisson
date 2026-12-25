module

public import NHBandPoisson.OpenDeletedBlockDecay

/-! The complement of any ring block is a path with the open Gaussian law. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W ℓ m : ℕ}

def ringDeletedBlockEquiv (a : Fin (m+3)) : Fin (m+2) ≃ DeletedBlock a where
  toFun j := ⟨j.succ+a, fun h ↦ Fin.succ_ne_zero j (add_right_cancel (h.trans (zero_add a).symm))⟩
  invFun b := (b.val-a).pred (sub_ne_zero.mpr b.property)
  left_inv j := by
    apply Fin.ext
    change (j.succ+a-a).val-1=j.val
    rw [add_sub_cancel_right,Fin.val_succ]
    omega
  right_inv b := by
    apply Subtype.ext
    change ((b.val-a).pred _).succ+a=b.val
    rw [Fin.succ_pred,sub_add_cancel]

def ringDeletedBlockSiteEquiv (W : ℕ) (a : Fin (m+3)) : Site W (m+2) ≃ DeletedBlockSite W a :=
  (ringDeletedBlockEquiv a).prodCongr (Equiv.refl _)

theorem ringDeletedBlockMatrix_reindex (T : BandMatrix W (m+3)) (a : Fin (m+3)) :
    (deletedBlockMatrix T a).submatrix (ringDeletedBlockSiteEquiv W a) (ringDeletedBlockSiteEquiv W a) =
      openTailMatrix (T.submatrix (ringBlockRotation W a) (ringBlockRotation W a)) := by
  ext i j
  rfl

theorem cyclicBlockDistance_le_openBlockDistance [NeZero ℓ] (i j : Fin ℓ) :
    cyclicBlockDistance i j ≤ openBlockDistance i j := by
  have h := cyclicBlockDistance_le_natAbs_of_shift i j ((j.val : ℤ)-(i.val : ℤ)) (by simp)
  have he : ((j.val : ℤ)-(i.val : ℤ)).natAbs = openBlockDistance i j := by
    unfold openBlockDistance
    omega
  exact h.trans_eq he

theorem ringDeletedBlockDistance_le (a : Fin (m+3)) (i j : Fin (m+2)) :
    cyclicBlockDistance (ringDeletedBlockEquiv a i).val (ringDeletedBlockEquiv a j).val ≤
      openBlockDistance i j := by
  change cyclicBlockDistance (i.succ+a) (j.succ+a) ≤ _
  rw [cyclicBlockDistance_rotate]
  refine (cyclicBlockDistance_le_openBlockDistance i.succ j.succ).trans_eq ?_
  simp only [openBlockDistance,Fin.val_succ,Nat.add_sub_add_right]

theorem blockMomentEnvelope_antitone_distance {W d e : ℕ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hde : d ≤ e) :
    blockMomentEnvelope W C c e ≤ blockMomentEnvelope W C c d := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (by exact_mod_cast hde) (neg_nonpos.mpr hc)) (by positivity)

theorem lintegral_ringDeletedBlockGreen_le {K : Set ℂ} {p C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hDecay : GaussianBoxBlockDecay W K p C c) (z : ℂ) (hz : z ∈ K)
    (a : Fin (m+3)) (b d : DeletedBlock a) :
    (∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a b d) ∂matrixLaw W (m+3)) ≤
      blockMomentEnvelope W C c (cyclicBlockDistance b.val d.val) := by
  let e := ringBlockRotation W a
  let μ := matrixLaw W (m+3)
  let μop := openMatrixLaw W (m+2)
  let R (A : BandMatrix W (m+3)) := A.submatrix e e
  let T (A : BandMatrix W (m+3)) := openTailMatrix (R A)
  have hR : MeasurePreserving R μ μ :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_blockRotation W a⟩
  have hT : MeasurePreserving T μ μop :=
    (⟨(continuous_id.matrix_submatrix openTailSite openTailSite).measurable,
      matrixLaw_map_ringTail W m⟩ : MeasurePreserving openTailMatrix μ μop).comp hR
  obtain ⟨i,rfl⟩ := (ringDeletedBlockEquiv a).surjective b
  obtain ⟨j,rfl⟩ := (ringDeletedBlockEquiv a).surjective d
  let F (A : BandMatrix W (m+2)) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ i j)
  have hF : Measurable F := measurable_boxResolventBlockFactor W i j z p
  have hS (A : BandMatrix W (m+3)) :
      (deletedBlockMatrix (shiftedBandMatrix A z) a).submatrix (ringDeletedBlockSiteEquiv W a)
        (ringDeletedBlockSiteEquiv W a) = shiftedBandMatrix (T A) z := by
    rw [ringDeletedBlockMatrix_reindex]
    have hr := submatrix_shiftedBandMatrix A z e.toEmbedding
    change (shiftedBandMatrix A z).submatrix e e = shiftedBandMatrix (R A) z at hr
    rw [hr]
    change openTailMatrix (shiftedBandMatrix (R A) z) = shiftedBandMatrix (openTailMatrix (R A)) z
    simp only [openTailMatrix_eq_ringTailSubmatrix]
    exact submatrix_shiftedBandMatrix (R A) z (ringTailSiteEmbedding W m)
  have hEq (A : BandMatrix W (m+3)) :
      deletedBlockGreen (shiftedBandMatrix A z) a (ringDeletedBlockEquiv a i) (ringDeletedBlockEquiv a j) =
        extractBlock (shiftedBandMatrix (T A) z)⁻¹ i j := by
    have h := congrArg Inv.inv (hS A)
    rw [Matrix.inv_submatrix_equiv] at h
    ext u v
    exact congrArg (fun M : BandMatrix W (m+2) ↦ M (i,u) (j,v)) h
  calc
    _ = ∫⁻ A, F (T A) ∂μ := lintegral_congr fun A ↦ congrArg (squareMassPower p) (hEq A)
    _ = boxResolventBlockMoment μop i j z p := hT.lintegral_comp hF
    _ ≤ _ := (hDecay.1 z hz (m+2) i j).trans
      (blockMomentEnvelope_antitone_distance hC hc (ringDeletedBlockDistance_le a i j))

end NHBandPoisson
