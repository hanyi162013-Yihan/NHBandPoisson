module

public import NHBandPoisson.InverseOverlapMarkedRegression

/-! At zero the deterministic mean of each pinned Jacobian row is
supported in the spectral column. Spreading that mean across its block
gives the exact coefficient of the cofactor numerator. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem determinantMoment_eq_zero_of_zero_column {I : Type*}
    [Fintype I] [DecidableEq I] (M : I → Matrix I I ℂ) (i : I)
    (h : ∀ r c,M r i c=0) : determinantMoment M=0 := by
  unfold determinantMoment
  apply Finset.sum_eq_zero
  intro σ _
  apply Finset.sum_eq_zero
  intro τ _
  have hz : (∏ r,M r (σ r) (τ r))=0 := by
    apply Finset.prod_eq_zero (i:=σ.symm i) (Finset.mem_univ _)
    rw [Equiv.apply_symm_apply,h]
  rw [hz,mul_zero]

private theorem card_siteBlock (k : Fin ℓ) :
    (Finset.univ.filter fun p : Site W ℓ ↦ p.1=k).card=W := by
  let e : Fin W ↪ Site W ℓ := ⟨fun j ↦ (k,j),fun _ _ h ↦ congrArg Prod.snd h⟩
  have h : Finset.univ.filter (fun p : Site W ℓ ↦ p.1=k)=Finset.univ.map e := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter,Finset.mem_map]
    simp only [Finset.mem_univ,true_and]
    exact ⟨fun hp ↦ ⟨p.2,Prod.ext hp.symm rfl⟩,fun ⟨j,hj⟩ ↦ by rw [← hj]; rfl⟩
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private theorem scaledAlignedMean_zero_eq_spectral (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hb : μ b=1) (r c : Site W ℓ) :
    scaledAlignedMean b a 0 μ r c=if c=(b,a) then -(alignedVector a μ r) else 0 := by
  unfold scaledAlignedMean jacobianRowMean
  rw [alignedPinnedParameter_at_pin,pinnedVector_alignedPinnedParameter b a 0 μ hb]
  by_cases hc : c=(b,a)
  · subst c
    simp [alignedColumnFactors,hb]
  · simp [hc,gaussianRowLift]

private theorem scaledAlignedMean_zero_vecMulVec (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k,0≤μ k) (hb : μ b=1) (r : Site W ℓ) :
    Matrix.vecMulVec (scaledAlignedMean b a 0 μ r) (fun j ↦ conj (scaledAlignedMean b a 0 μ r j))=
      coordinateMoment (b,a) (if r.2=a then (μ r.1:ℂ) else 0) := by
  ext c d
  simp only [Matrix.vecMulVec_apply,scaledAlignedMean_zero_eq_spectral b a μ hb,coordinateMoment,
    Matrix.of_apply]
  by_cases hc : c=(b,a) <;> by_cases hd : d=(b,a)
  · rw [ite_eq_left hc,ite_eq_left hd]
    by_cases hr : r.2=a
    · simp only [alignedVector,hr,Pi.single_eq_same,ite_true,map_neg,Complex.conj_ofReal,
        neg_mul_neg,hc,hd,and_self]
      rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (hμ r.1)]
    · simp [alignedVector,hr,hc,hd]
  · simp [hc,hd]
  · simp [hc,hd]
  · simp [hc,hd]

set_option maxHeartbeats 900000 in
theorem aligned_inverseOverlap_cofactorMoment_zero (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k,0<μ k) (hb : μ b=1) :
    let M := alignedScaledRowMoments b a 0 μ
    (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments M r (b,a))).re)=
      (determinantMoment M).re := by
  intro M
  let i : Site W ℓ := (b,a)
  let C := centeredAlignedRowMoment b a 0 μ
  let v (k : Fin ℓ) := scaledAlignedMean b a 0 μ (k,a)
  have hV (k : Fin ℓ) : Matrix.vecMulVec (v k) (fun j ↦ conj (v k j))=
      coordinateMoment i (μ k:ℂ) := by
    exact (scaledAlignedMean_zero_vecMulVec b a μ (fun j ↦ (hμ j).le) hb (k,a)).trans (by simp [i])
  have hM (r : Site W ℓ) :
      M r=C r+coordinateMoment i (if r.2=a then (μ r.1:ℂ) else 0) := by
    rw [show M r=alignedScaledRowMoments b a 0 μ r from rfl,
      alignedScaledRowMoments_eq_centered_add_mean,
      scaledAlignedMean_zero_vecMulVec b a μ (fun j ↦ (hμ j).le) hb]
  have hLeft (r : Site W ℓ) :
      M r=C r+(if r=(r.1,a) then Matrix.vecMulVec (v r.1) (fun j ↦ conj (v r.1 j)) else 0) := by
    rw [hM,hV]
    by_cases h : r.2=a
    · have he : r=(r.1,a) := Prod.ext rfl h
      rw [ite_eq_left h,ite_eq_left he]
    · rw [ite_eq_right h,ite_eq_right (fun he ↦ h (congrArg Prod.snd he))]
      ext c d
      simp [coordinateMoment]
  have hRight (r : Site W ℓ) :
      (((Finset.univ.filter (fun j : Site W ℓ ↦ j.1=r.1)).card:ℂ)⁻¹) •
        Matrix.vecMulVec (v r.1) (fun j ↦ conj (v r.1 j))=
      coordinateMoment i ((μ r.1/(W:ℝ):ℝ):ℂ) := by
    rw [hV,card_siteBlock,Complex.ofReal_div,Complex.ofReal_natCast]
    ext c d
    simp [coordinateMoment,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hSpread : determinantMoment M=determinantMoment
      (fun r ↦ C r+coordinateMoment i ((μ r.1/(W:ℝ):ℝ):ℂ)) := by
    rw [show M=fun r ↦ C r+(if r=(r.1,a) then
          Matrix.vecMulVec (v r.1) (fun j ↦ conj (v r.1 j)) else 0) from funext hLeft,
      determinantMoment_spread_blockMeans C Prod.fst (fun k ↦ (k,a)) (fun _ ↦ rfl)
        (fun r s hrs ↦ centeredAlignedRowMoment_eq_of_block_eq b a 0 μ hμ hb hrs) v
        (fun k j ↦ conj (v k j))]
    simp_rw [hRight]
  have hC : determinantMoment C=0 := by
    apply determinantMoment_eq_zero_of_zero_column C i
    intro r c
    rw [show C r i c=centeredAlignedRowMoment b a 0 μ r (b,a) c from rfl,
      centeredAlignedRowMoment_projection b a 0 μ hμ hb]
    simp
  have hDelete (r : Site W ℓ) : spectralDeletionMoments M r i=spectralDeletionMoments C r i := by
    rw [show M=fun r ↦ C r+coordinateMoment i (if r.2=a then (μ r.1:ℂ) else 0) from funext hM,
      spectralDeletionMoments_add_coordinate]
  change (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments M r i)).re)=_
  rw [hSpread,determinantMoment_spectralPerturbation_eq,hC,zero_add,Complex.re_sum]
  simp_rw [hDelete,Complex.re_ofReal_mul]

theorem aligned_unscaled_inverseOverlap_cofactorMoment_zero (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k,0<μ k) (hb : μ b=1) :
    let M := jacobianRowSecondMoment (b,a) (alignedPinnedParameter b a 0 μ)
    (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments M r (b,a))).re)=
      (determinantMoment M).re := by
  intro J
  let M := alignedScaledRowMoments b a 0 μ
  let s := ∏ k, μ k
  let d := alignedColumnFactors a μ
  have hs : 0<s := Finset.prod_pos (fun k _ ↦ hμ k)
  have hd : d (b,a)=1 := by simp [d,alignedColumnFactors,hb]
  have hS (r : Site W ℓ) :
      determinantMoment (spectralDeletionMoments M r (b,a))=
        (s:ℂ)*determinantMoment (spectralDeletionMoments J r (b,a)) := by
    change determinantMoment (spectralDeletionMoments (scaleMomentColumns d J) r (b,a))=_
    rw [determinantMoment_spectralDeletion_scaleColumns d J r (b,a) hd]
    unfold s d
    rw [norm_prod_alignedColumnFactors_sq a μ (fun k ↦ (hμ k).le)]
  have hD : determinantMoment M=(s:ℂ)*determinantMoment J :=
    determinantMoment_alignedScaledRowMoments b a 0 μ (fun k ↦ (hμ k).le)
  have h := aligned_inverseOverlap_cofactorMoment_zero b a μ hμ hb
  change (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments M r (b,a))).re)=
    (determinantMoment M).re at h
  simp_rw [hS,hD,Complex.re_ofReal_mul] at h
  apply mul_left_cancel₀ hs.ne'
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun _ _ ↦ by ring)).trans h

private theorem expectedInverseOverlapAdjugateNumerator_aligned_zero (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k,0<μ k) (hb : μ b=1) :
    expectedInverseOverlapAdjugateNumerator 0 (alignedVector a μ)=
      expectedInvariantJacobian 0 (alignedVector a μ) := by
  let i : Site W ℓ := (b,a)
  let x := alignedPinnedParameter b a 0 μ
  let v := pinnedVector i x
  have hv : v=alignedVector a μ := pinnedVector_alignedPinnedParameter b a 0 μ hb
  have hx : x i=0 := alignedPinnedParameter_at_pin b a 0 μ
  have hRow (r : Site W ℓ) : 0<∑ j,‖rowCoefficients v r j‖^2 := by
    rw [hv]
    exact rowCoefficients_norm_sq_pos_aligned a μ hμ r
  let G (r : Site W ℓ) (y : BandRows W ℓ) :=
    (μ r.1/(W:ℝ))*‖(deletedPinnedResidualJacobian i r x y).det‖^2
  have hG (r : Site W ℓ) : Integrable (G r) (rowsLaw W ℓ) :=
    (integrable_deletedPinnedResidualJacobian_norm_sq i r x).const_mul _
  have hSum (y : BandRows W ℓ) :
      inverseOverlapAdjugateNumerator (conditionedMatrix v (x i • v) y-x i • 1)=∑ r,G r y := by
    rw [inverseOverlapAdjugateNumerator_eq_cofactorSum _ i x
      (conditionedMatrix_mulVec_of_row_norm_pos v (x i • v) hRow y)]
    apply Finset.sum_congr rfl
    intro r _
    unfold G
    have hm : blockMass v r.1=μ r.1 := by
      rw [hv,blockMass_alignedVector a μ r.1 (hμ _).le]
    rw [hm,norm_deletedPinnedResidualJacobian_eq_cofactor]
  have hI (r : Site W ℓ) :
      (∫ y,G r y ∂rowsLaw W ℓ)=
        (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments (jacobianRowSecondMoment i x) r i)).re := by
    have h := integral_deletedPinnedResidualJacobian_eq_determinantMoment i r x
    rw [integral_complex_ofReal] at h
    unfold G
    rw [integral_const_mul,show
      (∫ y,‖(deletedPinnedResidualJacobian i r x y).det‖^2 ∂rowsLaw W ℓ)=_ from congrArg Complex.re h]
  rw [← hv,← hx,← lintegral_inverseOverlapAdjugateNumerator_conditioned,
    ← expectedPinnedSquaredJacobian_eq_invariant_of_row_norm_pos i x hRow]
  simp_rw [hSum]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun r _ ↦ hG r))
    (ae_of_all _ (fun y ↦ Finset.sum_nonneg (fun r _ ↦
      mul_nonneg (div_nonneg (hμ r.1).le (Nat.cast_nonneg _)) (sq_nonneg _)))),
    integral_finsetSum _ (fun r _ ↦ hG r),expectedPinnedSquaredJacobian_eq_determinantMoment]
  simp_rw [hI]
  exact congrArg ENNReal.ofReal (aligned_unscaled_inverseOverlap_cofactorMoment_zero b a μ hμ hb)

/-- The conditional inverse overlap at zero is exactly one after
division by the ordinary eigenline Jacobian. -/
theorem expectedInverseOverlapAdjugateNumerator_zero (hW : 0<W) (hℓ : 0<ℓ)
    (v : BandVector W ℓ) (hv : ∀ b,0<blockMass v b) :
    expectedInverseOverlapAdjugateNumerator 0 v=expectedInvariantJacobian 0 v := by
  let b : Fin ℓ := ⟨0,hℓ⟩
  let a : Fin W := ⟨0,hW⟩
  let m := blockMass v b
  let u : ℂ := ((Real.sqrt m:ℂ))⁻¹
  have hm : 0<m := hv b
  have hms : 0<Real.sqrt m := Real.sqrt_pos_of_pos hm
  have hu : u≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hms.ne')
  let μ := blockMass (u • v)
  have hScale (k : Fin ℓ) : μ k=‖u‖^2*blockMass v k := by
    unfold μ blockMass
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  have hμ (k : Fin ℓ) : 0<μ k := by
    rw [hScale]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) (hv k)
  have hb : μ b=1 := by
    rw [hScale]
    have hn : ‖u‖^2=m⁻¹ := by
      unfold u
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hms,inv_pow,Real.sq_sqrt hm.le]
    rw [hn]
    exact inv_mul_cancel₀ hm.ne'
  obtain ⟨V,hV,hV',hAlign⟩ := exists_diagonalBlock_mulVec_eq_aligned a (u • v)
  have hAlign' : diagonalBlockMatrix V *ᵥ (u • v)=alignedVector a μ := hAlign
  rw [← expectedInverseOverlapAdjugateNumerator_smul 0 hu v,← expectedInvariantJacobian_smul 0 hu v,
    ← expectedInverseOverlapAdjugateNumerator_diagonalBlock_mulVec 0 V hV hV',
    ← expectedInvariantJacobian_diagonalBlock_mulVec 0 V hV hV',hAlign']
  exact expectedInverseOverlapAdjugateNumerator_aligned_zero b a μ hμ hb

end NHBandPoisson
