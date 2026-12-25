module

public import NHBandPoisson.RingFirstBlockStep

/-! Bound the two directions in a periodic resolvent by the two endpoint
moments of the path left after deleting its source block. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ENNReal

namespace NHBandPoisson

variable {W m ℓ : ℕ}

theorem squareMassPower_add_le_two {I J : Type*} [Fintype I] [Fintype J]
    {p : ℝ} (hp : 0<p) (hp' : p≤1) (A B : Matrix I J ℂ) :
    squareMassPower p (A+B)≤2*(squareMassPower p A+squareMassPower p B) := by
  have hMass : matrixSquareMass (A+B)≤2*(matrixSquareMass A+matrixSquareMass B) := by
    simp_rw [← frobenius_norm_sq_eq_matrixSquareMass]
    have h := pow_le_pow_left₀ (norm_nonneg (A+B)) (norm_add_le A B) 2
    nlinarith [sq_nonneg (‖A‖-‖B‖)]
  have hA := matrixSquareMass_nonneg A
  have hB := matrixSquareMass_nonneg B
  have h2 : (2 : ℝ)^p≤2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp'
  unfold squareMassPower
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*(matrixSquareMass A+matrixSquareMass B))^p :=
      Real.rpow_le_rpow (matrixSquareMass_nonneg _) hMass hp.le
    _ = 2^p*(matrixSquareMass A+matrixSquareMass B)^p :=
      Real.mul_rpow (by norm_num) (add_nonneg hA hB)
    _ ≤ 2*(matrixSquareMass A^p+matrixSquareMass B^p) :=
      mul_le_mul h2 (real_add_rpow_le_sum hA hB hp hp') (by positivity) (by norm_num)

theorem lintegral_ringFirstBlock_bondFactor_le (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1)
    (i j : Fin (m+2)) (hAdj : Adjacent (0 : Fin (m+3)) i.succ) :
    (∫⁻ A, squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ 0 0) *
      (squareMassPower p (extractBlock A 0 i.succ)*
        squareMassPower p (extractBlock (shiftedBandMatrix (openTailMatrix A) z)⁻¹ i j))
      ∂matrixLaw W (m+3)) ≤
      openResolventBlockStepCost W p * boxResolventBlockMoment (openMatrixLaw W (m+2)) i j z p := by
  let μ := matrixLaw W (m+3)
  let B (A : BandMatrix W (m+3)) := squareMassPower p (extractBlock A 0 i.succ)
  let F (A : BandMatrix W (m+2)) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ i j)
  let J (A : BandMatrix W (m+3)) := F (openTailMatrix A)
  let g (A : BandMatrix W (m+3)) := B A*J A
  have hB : Measurable B := (measurable_squareMassPower p).comp (measurable_extractBlock W 0 i.succ)
  have hF : Measurable F := measurable_boxResolventBlockFactor W i j z p
  have hM : MeasurePreserving (openTailMatrix (W := W) (n := m+2)) μ (openMatrixLaw W (m+2)) :=
    ⟨(continuous_id.matrix_submatrix openTailSite openTailSite).measurable,matrixLaw_map_ringTail W m⟩
  have hJ : Measurable J := hF.comp hM.measurable
  have hg : Measurable g := hB.mul hJ
  have hSub (A D : BandMatrix W (m+3)) (c : Fin (m+3)) (h : bondExteriorEq 0 c A D) :
      openTailMatrix A=openTailMatrix D := by
    ext u v
    exact h _ _ (Or.inl (Fin.succ_ne_zero u.1))
  have hgE (A D : BandMatrix W (m+3)) (h : blockExteriorEq 0 A D) : g A=g D := by
    have hBond : extractBlock A 0 i.succ=extractBlock D 0 i.succ := by
      ext u v
      exact h _ _ (Or.inr (Fin.succ_ne_zero i))
    unfold g B J
    rw [hSub A D 0 h,hBond]
  have hJE (A D : BandMatrix W (m+3)) (h : bondExteriorEq 0 i.succ A D) : J A=J D := by
    unfold J
    rw [hSub A D i.succ h]
  calc
    _ ≤ gaussianDiagonalInverseBound W W p*(∫⁻ A, g A ∂μ) :=
      lintegral_ringDiagonalSchurMoment_weighted_le hW 0 z hp hp' g hg hgE
    _ ≤ gaussianDiagonalInverseBound W W p*(ENNReal.ofReal (2*(W : ℝ))*(∫⁻ A, J A ∂μ)) :=
      mul_le_mul_of_nonneg_left (lintegral_ringBoxBond_weighted_le hW hAdj hp.le hp'.le J hJ hJE) zero_le
    _ = _ := by
      rw [show (∫⁻ A, J A ∂μ) = boxResolventBlockMoment (openMatrixLaw W (m+2)) i j z p from hM.lintegral_comp hF]
      unfold openResolventBlockStepCost
      rw [mul_assoc]

theorem ringBoxResolventBlockMoment_diag_le (hW : 0<W) (a : Fin ℓ) (z : ℂ) {p : ℝ}
    (hp : 0<p) (hp' : p<1) :
    boxResolventBlockMoment (matrixLaw W ℓ) a a z p≤gaussianDiagonalInverseBound W W p := by
  have h := lintegral_ringDiagonalSchurMoment_weighted_le hW a z hp hp' (fun _ ↦ 1) measurable_const
    (fun _ _ _ ↦ rfl)
  simpa [boxResolventBlockMoment] using h

theorem ringBoxResolventBlockMoment_first_step (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1)
    (j : Fin (m+2)) :
    boxResolventBlockMoment (matrixLaw W (m+3)) 0 j.succ z p ≤
      2*openResolventBlockStepCost W p*
        (boxResolventBlockMoment (openMatrixLaw W (m+2)) 0 j z p+
          boxResolventBlockMoment (openMatrixLaw W (m+2)) (Fin.last (m+1)) j z p) := by
  let μ := matrixLaw W (m+3)
  let l := Fin.last (m+1)
  let D (A : BandMatrix W (m+3)) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ 0 0)
  let B (i : Fin (m+2)) (A : BandMatrix W (m+3)) := squareMassPower p (extractBlock A 0 i.succ)
  let J (i : Fin (m+2)) (A : BandMatrix W (m+3)) :=
    squareMassPower p (extractBlock (shiftedBandMatrix (openTailMatrix A) z)⁻¹ i j)
  let g (i : Fin (m+2)) (A : BandMatrix W (m+3)) := D A*(B i A*J i A)
  have hM : Measurable (openTailMatrix (W := W) (n := m+2)) :=
    (continuous_id.matrix_submatrix openTailSite openTailSite).measurable
  have hg (i : Fin (m+2)) : Measurable (g i) := by
    unfold g
    exact (measurable_boxResolventBlockFactor W 0 0 z p).mul
      (((measurable_squareMassPower p).comp (measurable_extractBlock W 0 i.succ)).mul
        ((measurable_boxResolventBlockFactor W i j z p).comp hM))
  have hAdj₀ : Adjacent (0 : Fin (m+3)) (Fin.succ 0) := (ringAdjacent_zero_succ_iff 0).mpr (Or.inl rfl)
  have hAdj₁ : Adjacent (0 : Fin (m+3)) l.succ := (ringAdjacent_zero_succ_iff l).mpr (Or.inr rfl)
  have hB₀ := lintegral_ringFirstBlock_bondFactor_le hW z hp hp' 0 j hAdj₀
  have hB₁ := lintegral_ringFirstBlock_bondFactor_le hW z hp hp' l j hAdj₁
  calc
    _ ≤ ∫⁻ A, 2*(g 0 A+g l A) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_ringMatrixLaw_supported W (m+3),ae_ring_deletedBlock_det_ne_zero hW z 0,
        ae_ringTail_shifted_det_ne_zero hW z] with A hA hAD hD
      let T := shiftedBandMatrix A z
      have h := ringResolvent_firstBlock_step T (ringPathSupportedMatrix_shift A hA z) hAD.1 hD j
      have hT : openTailMatrix T=shiftedBandMatrix (openTailMatrix A) z := by
        simp only [openTailMatrix_eq_ringTailSubmatrix]
        exact submatrix_shiftedBandMatrix A z (ringTailSiteEmbedding W m)
      have hNe (i : Fin (m+2)) : (0 : Fin (m+3))≠i.succ := (Fin.succ_ne_zero i).symm
      rw [extractBlock_shiftedBandMatrix_of_ne A z (hNe 0),
        extractBlock_shiftedBandMatrix_of_ne A z (hNe l),hT] at h
      change squareMassPower p (extractBlock T⁻¹ 0 j.succ)≤_
      rw [h,show ∀ M : Matrix (Fin W) (Fin W) ℂ, squareMassPower p (-M)=squareMassPower p M from
        fun M ↦ by unfold squareMassPower; rw [matrixSquareMass_neg]]
      refine (squareMassPower_mul_le hp.le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (squareMassPower_add_le_two hp hp'.le _ _) zero_le).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (squareMassPower_mul_le hp.le _ _) (squareMassPower_mul_le hp.le _ _)) zero_le) zero_le).trans_eq ?_
      unfold g D B J T
      ring
    _ = 2*((∫⁻ A, g 0 A ∂μ)+(∫⁻ A, g l A ∂μ)) := by
      rw [lintegral_const_mul _ (show Measurable (fun A ↦ g 0 A+g l A) from (hg 0).add (hg l)),
        lintegral_add_left (hg 0)]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hB₀ hB₁) (show (0:ℝ≥0∞)≤2 by norm_num)
      exact h.trans_eq (by ring)

end NHBandPoisson
