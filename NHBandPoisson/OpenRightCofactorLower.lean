module

public import NHBandPoisson.OpenRightAffineRows

/-! The lower spectral-row comparison in Appendix C. The variance of
one Gaussian input column compensates the affine shift of each row. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W ℓ n : ℕ}

theorem openRightAffineRowMoment_posSemidef (v : BandVector W ℓ) (z : ℂ) (i r : Site W ℓ) :
    (openRightAffineRowMoment v z i r).PosSemidef :=
  ((Matrix.posSemidef_self_mul_conjTranspose _).smul (entryVariance_nonneg _)).add
    (Matrix.posSemidef_vecMulVec_self_star _)

theorem openRightAffineRowMoment_compensated (hW : 0<W) (v : BandVector W ℓ)
    (z : ℂ) (hz : ‖z‖≤1) (i r : Site W ℓ) :
    (openRightAffineRowMoment v z i r-
      coordinateMoment i ((‖v r‖^2/(8*(W:ℝ)):ℝ):ℂ)).PosSemidef := by
  let A := openRightAffineRowLinear v i r
  let m := openRightAffineRowOffset v z i r
  let d := openKernelDiagonalLabel r
  let C := 8*(W:ℝ)
  have hC : 0<C := by dsimp [C]; positivity
  have hC₂ : 2≤C := by
    have h := (show (1:ℝ)≤W by exact_mod_cast hW)
    dsimp [C]
    linarith
  have hV : C*entryVariance W=8/3 := by
    rw [entryVariance_eq_inv_three_width]
    have hw : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
    unfold C
    field_simp
  have hZ : 2*‖z‖^2≤C*entryVariance W := by
    rw [hV]
    have hSq : ‖z‖^2≤1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2
    linarith
  have h := compensatedAffineMoment_posSemidef A d m z (entryVariance_nonneg _) hC₂ hZ
  have hA : m+z • A.col d=openRightAffineRowAnchor v i r := by
    dsimp only [m,openRightAffineRowOffset,A,d]
    abel
  rw [hA] at h
  have hCoord : Matrix.vecMulVec (openRightAffineRowAnchor v i r) (star (openRightAffineRowAnchor v i r))=
      coordinateMoment i ((‖v r‖^2:ℝ):ℂ) := by
    ext p q
    by_cases hp : p=i <;> by_cases hq : q=i
    · subst p q
      simp [openRightAffineRowAnchor,coordinateMoment,Matrix.vecMulVec_apply,Complex.mul_conj',
        Complex.ofReal_pow]
    · simp [openRightAffineRowAnchor,coordinateMoment,Matrix.vecMulVec_apply,hp,hq]
    · simp [openRightAffineRowAnchor,coordinateMoment,Matrix.vecMulVec_apply,hp,hq]
    · simp [openRightAffineRowAnchor,coordinateMoment,Matrix.vecMulVec_apply,hp,hq]
  rw [hCoord] at h
  have hh := h.smul (inv_nonneg.mpr hC.le)
  change (C⁻¹ • (C • openRightAffineRowMoment v z i r-coordinateMoment i ((‖v r‖^2:ℝ):ℂ))).PosSemidef at hh
  rw [smul_sub,smul_smul,inv_mul_cancel₀ hC.ne',one_smul] at hh
  have hScale : C⁻¹ • coordinateMoment i ((‖v r‖^2:ℝ):ℂ)=
      coordinateMoment i ((‖v r‖^2/C:ℝ):ℂ) := by
    ext p q
    by_cases hp : p=i <;> by_cases hq : q=i <;>
      simp [coordinateMoment,hp,hq,Complex.real_smul,div_eq_mul_inv,mul_comm]
  rwa [hScale] at hh

theorem openRightAffineRowLinear_eq_cofactorCoeff (v : BandVector W ℓ) (i s r c : Site W ℓ)
    (hr : r≠s) (hc : c≠i) :
    openRightAffineRowLinear v i r c=kernelCofactorRowCoeff v s r c := by
  funext j
  simp [openRightAffineRowLinear,kernelCofactorRowCoeff,hr,hc]

theorem openRightAffineRowOffset_eq_cofactorMean (v : BandVector W ℓ) (z : ℂ)
    (i s r c : Site W ℓ) (hr : r≠s) (hc : c≠i) :
    openRightAffineRowOffset v z i r c=kernelCofactorRowMean z v i s r c := by
  rw [show openRightAffineRowOffset v z i r c=
    -(z*openRightAffineRowLinear v i r c (openKernelDiagonalLabel r)) by
      simp [openRightAffineRowOffset,openRightAffineRowAnchor,Pi.single_eq_of_ne hc,Matrix.col_apply]]
  rw [openRightAffineRowLinear_eq_cofactorCoeff v i s r c hr hc]
  by_cases h : OpenAdjacent r.1 c.1
  · let j : OpenKernelActive r := ⟨c,h⟩
    let d := openKernelDiagonalLabel r
    have hEq : d=j↔r=c := ⟨fun he ↦ congrArg Subtype.val he,fun he ↦ Subtype.ext he⟩
    simp only [kernelCofactorRowCoeff,kernelCofactorRowMean,ite_eq_right hr,dite_eq_left h,
      gaussianResidualCoefficients,gaussianRowLift,hEq,d,j]
    simp only [openKernelDiagonalLabel]
    split_ifs <;> ring
  · have he : r≠c := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    simp [kernelCofactorRowCoeff,kernelCofactorRowMean,hr,h,he]

theorem spectralDeletion_openRightAffineRowMoment_eq_cofactor
    (v : BandVector W ℓ) (z : ℂ) (i s : Site W ℓ) :
    spectralDeletionMoments (openRightAffineRowMoment v z i) s i=
      spectralDeletionMoments (kernelCofactorRowSecondMoment z v i s) s i := by
  funext r
  ext c d
  have h (j : {k : Site W ℓ // k≠s}) : Equiv.swap s i j.val≠i := by
    intro he
    exact j.property ((Equiv.swap s i).injective (he.trans (Equiv.swap_apply_left s i).symm))
  simp only [spectralDeletionMoments,Matrix.submatrix_apply,openRightAffineRowMoment,
    kernelCofactorRowSecondMoment,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,Complex.real_smul]
  rw [openRightAffineRowLinear_eq_cofactorCoeff v i s r.val _ r.property (h c),
    openRightAffineRowLinear_eq_cofactorCoeff v i s r.val _ r.property (h d),
    openRightAffineRowOffset_eq_cofactorMean v z i s r.val _ r.property (h c),
    openRightAffineRowOffset_eq_cofactorMean v z i s r.val _ r.property (h d)]
  simp [entryVariance]

theorem determinantMoment_spectralDeletion_openRightAffineRowMoment_eq_cofactor
    (v : BandVector W ℓ) (z : ℂ) (i s : Site W ℓ) :
    determinantMoment (spectralDeletionMoments (openRightAffineRowMoment v z i) s i)=
      determinantMoment (kernelCofactorRowSecondMoment z v i s) := by
  let M := kernelCofactorRowSecondMoment z v i s
  have hm : M s=coordinateMoment i 1 := by
    ext p q
    by_cases hp : p=i <;> by_cases hq : q=i <;>
      simp [M,kernelCofactorRowSecondMoment,coordinateMoment,kernelCofactorRowCoeff,kernelCofactorRowMean,hp,hq]
  rw [spectralDeletion_openRightAffineRowMoment_eq_cofactor,← one_mul (determinantMoment _),
    ← determinantMoment_update_spectral_general,← hm,Function.update_eq_self]

theorem openRightAffineRowMoment_spectral_sum_le (hW : 0<W) (v : BandVector W ℓ)
    (z : ℂ) (hz : ‖z‖≤1) (i : Site W ℓ) :
    (∑ s, (‖v s‖^2/(8*(W:ℝ)))*(determinantMoment (kernelCofactorRowSecondMoment z v i s)).re)≤
      (determinantMoment (openRightAffineRowMoment v z i)).re := by
  have h := weighted_spectralDeletion_le_of_nonneg_compensatedMoment
    (openRightAffineRowMoment v z i) i (fun r ↦ ‖v r‖^2/(8*(W:ℝ)))
    (determinantMoment_nonneg _ (fun r ↦ openRightAffineRowMoment_compensated hW v z hz i r))
  simp_rw [determinantMoment_spectralDeletion_openRightAffineRowMoment_eq_cofactor] at h
  exact h


theorem openRightComparisonJacobian_le_expectedOpenInvariantJacobian (hW : 0<W)
    (a : Fin W) (z : ℂ) (hz : ‖z‖≤1) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) :
    openRightComparisonJacobian a z μ≤ENNReal.ofReal (8*(W:ℝ))*
      expectedOpenInvariantJacobian z (alignedVector a μ) := by
  let v := alignedVector a μ
  let i : Site W (n+1) := (Fin.last n,a)
  let C := 8*(W:ℝ)
  let D := (determinantMoment (openRightAffineRowMoment v z i)).re
  let Q (b : Fin (n+1)) := (determinantMoment (kernelCofactorRowSecondMoment z v i (b,a))).re
  have hC : 0<C := by dsimp [C]; positivity
  have hQ (b : Fin (n+1)) : 0≤Q b := by
    unfold Q
    rw [← determinantMoment_spectralDeletion_openRightAffineRowMoment_eq_cofactor]
    exact determinantMoment_nonneg _ fun r ↦ (openRightAffineRowMoment_posSemidef v z i r.val).submatrix _
  have hSum (b : Fin (n+1)) :
      (∑ e : Fin W, (‖v (b,e)‖^2/C)*(determinantMoment
        (kernelCofactorRowSecondMoment z v i (b,e))).re)=μ b/C*Q b := by
    rw [Finset.sum_eq_single a]
    · simp [v,alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hμ b).le,Q]
    · intro e _ he
      simp [v,alignedVector,he]
    · simp
  have hD : (∑ b, μ b*Q b)≤C*D := by
    have h := openRightAffineRowMoment_spectral_sum_le hW v z hz i
    rw [Fintype.sum_prod_type] at h
    change (∑ b, ∑ e : Fin W, (‖v (b,e)‖^2/C)*(determinantMoment
      (kernelCofactorRowSecondMoment z v i (b,e))).re)≤D at h
    simp_rw [hSum] at h
    have he : (∑ b, μ b/C*Q b)=(∑ b, μ b*Q b)/C := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [he] at h
    exact ((div_le_iff₀ hC).mp h).trans_eq (mul_comm _ _)
  have hQ' (b : Fin (n+1)) : openRightCofactorSquaredMean z v i (b,a)=ENNReal.ofReal (Q b) :=
    lintegral_openKernel_anchoredCofactor_eq_determinantMoment z v i (b,a)
  have hD' : ENNReal.ofReal D=ENNReal.ofReal (μ (Fin.last n))*expectedOpenInvariantJacobian z v := by
    unfold D
    rw [← lintegral_openRightSpectralColumn_eq_moment]
    let Y (A : BandMatrix W (n+1)) := openKernelFullResidual v (shiftedBandMatrix A z)
    have hY := ae_openKernelFullResidual_mulVec_eq_zero z v (fun b ↦ by
      rw [show v=alignedVector a μ from rfl,blockMass_alignedVector a μ b (hμ b).le]
      exact hμ b)
    have hV : ‖v i‖^2=μ (Fin.last n) := by
      simp [v,i,alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hμ _).le]
    have hV' : v i≠0 := by
      intro h
      simp [h] at hV
      exact (hμ _).ne' hV.symm
    have hMeas : Measurable (fun A : BandMatrix W (n+1) ↦ ENNReal.ofReal (‖(Y A).charpoly.coeff 1‖^2)) :=
      ENNReal.measurable_ofReal.comp (((continuous_charpoly_coeff 1).comp
        ((continuous_openKernelFullResidual v).comp (continuous_shiftedBandMatrix z))).norm.pow 2).measurable
    change (∫⁻ A, ENNReal.ofReal (‖((Y A).updateCol i v).det‖^2) ∂openMatrixLaw W (n+1))=
      ENNReal.ofReal (μ (Fin.last n))*
        ∫⁻ A, ENNReal.ofReal (‖(Y A).charpoly.coeff 1‖^2) ∂openMatrixLaw W (n+1)
    rw [← lintegral_const_mul _ hMeas]
    apply lintegral_congr_ae
    filter_upwards [hY] with A hA
    rw [norm_det_updateCol_kernel_eq (Y A) i v hV' hA,mul_pow,hV,ENNReal.ofReal_mul (hμ _).le]
  have hMi : 0<μ (Fin.last n) := hμ _
  have hENN := ENNReal.ofReal_le_ofReal hD
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ mul_nonneg (hμ b).le (hQ b)),
    ENNReal.ofReal_mul hC.le,hD'] at hENN
  simp_rw [ENNReal.ofReal_mul (hμ _).le,← hQ' _] at hENN
  unfold openRightComparisonJacobian
  refine (mul_le_mul_of_nonneg_left hENN zero_le).trans_eq ?_
  have hi : ENNReal.ofReal (μ (Fin.last n))≠0 := (ENNReal.ofReal_pos.mpr hMi).ne'
  rw [show ENNReal.ofReal (μ (Fin.last n))⁻¹*(ENNReal.ofReal C*
      (ENNReal.ofReal (μ (Fin.last n))*expectedOpenInvariantJacobian z v))=
      (ENNReal.ofReal (μ (Fin.last n))⁻¹*ENNReal.ofReal (μ (Fin.last n)))*
        (ENNReal.ofReal C*expectedOpenInvariantJacobian z v) by ac_rfl,
    ENNReal.ofReal_inv_of_pos hMi,ENNReal.inv_mul_cancel hi ENNReal.ofReal_ne_top,one_mul]

end NHBandPoisson
