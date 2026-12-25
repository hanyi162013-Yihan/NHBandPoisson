module

public import NHBandPoisson.AdjugateBlockInvariance
public import NHBandPoisson.AlignedExpectedCofactor
public import NHBandPoisson.AlignedJacobian

/-! The invariant form of the factor-four inverse-overlap estimate holds
on every exact Gaussian eigenline fiber with positive block masses. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def expectedInverseOverlapAdjugateNumerator (z : ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (inverseOverlapAdjugateNumerator (matrixRegression v (z • v) A-z • 1))
    ∂matrixLaw W ℓ

theorem measurable_inverseOverlapAdjugateNumerator_regression (z : ℂ) (v : BandVector W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦
      ENNReal.ofReal (inverseOverlapAdjugateNumerator (matrixRegression v (z • v) A-z • 1))) :=
  ENNReal.measurable_ofReal.comp (continuous_inverseOverlapAdjugateNumerator.comp
    ((continuous_matrixRegression v (z • v)).sub continuous_const)).measurable

theorem expectedInverseOverlapAdjugateNumerator_smul (z : ℂ) {c : ℂ} (hc : c≠0) (v : BandVector W ℓ) :
    expectedInverseOverlapAdjugateNumerator z (c • v)=expectedInverseOverlapAdjugateNumerator z v := by
  unfold expectedInverseOverlapAdjugateNumerator
  apply lintegral_congr
  intro A
  rw [smul_comm z c v,matrixRegression_smul hc]

theorem expectedInverseOverlapAdjugateNumerator_diagonalBlock_mulVec (z : ℂ)
    (V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hV : ∀ b, V b*(V b)ᴴ=1)
    (hV' : ∀ b, (V b)ᴴ*V b=1) (v : BandVector W ℓ) :
    expectedInverseOverlapAdjugateNumerator z (diagonalBlockMatrix V *ᵥ v)=
      expectedInverseOverlapAdjugateNumerator z v := by
  let D := diagonalBlockMatrix V
  let C (A : BandMatrix W ℓ) := D*A*Dᴴ
  have hC : Measurable C := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hmap : (matrixLaw W ℓ).map C=matrixLaw W ℓ := matrixLaw_map_diagonalBlock_conjugation V hV
  have hD : D*Dᴴ=1 := diagonalBlockMatrix_mul_conjTranspose V hV
  unfold expectedInverseOverlapAdjugateNumerator
  nth_rw 1 [← hmap]
  rw [lintegral_map (measurable_inverseOverlapAdjugateNumerator_regression z (D *ᵥ v)) hC]
  apply lintegral_congr
  intro A
  change ENNReal.ofReal (inverseOverlapAdjugateNumerator
    (matrixRegression (D *ᵥ v) (z • (D *ᵥ v)) (D*A*Dᴴ)-z • 1))=_
  rw [← Matrix.mulVec_smul,matrixRegression_diagonalBlock_conjugation V hV']
  have hShift (B : BandMatrix W ℓ) : D*B*Dᴴ-z • 1=D*(B-z • 1)*Dᴴ := by
    rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hD]
  rw [hShift,inverseOverlapAdjugateNumerator_blockConjugation V hV hV']

set_option maxHeartbeats 850000 in
theorem expectedInverseOverlapAdjugateNumerator_aligned_le (b : Fin ℓ) (a : Fin W) (z : ℂ) (hz : ‖z‖≤1)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1) :
    expectedInverseOverlapAdjugateNumerator z (alignedVector a μ)≤
      4*expectedInvariantJacobian z (alignedVector a μ) := by
  let i : Site W ℓ := (b,a)
  let x := alignedPinnedParameter b a z μ
  let v := pinnedVector i x
  let U := expectedPinnedSquaredJacobian i x
  let G (r : Site W ℓ) (y : BandRows W ℓ) :=
    (μ r.1/(W:ℝ))*‖(deletedPinnedResidualJacobian i r x y).det‖^2
  have hv : v=alignedVector a μ := pinnedVector_alignedPinnedParameter b a z μ hb
  have hx : x i=z := alignedPinnedParameter_at_pin b a z μ
  have hRow (r : Site W ℓ) : 0<∑ j, ‖rowCoefficients v r j‖^2 := by
    rw [hv]
    exact rowCoefficients_norm_sq_pos_aligned a μ hμ r
  have hD : U=expectedInvariantJacobian z (alignedVector a μ) := by
    unfold U
    rw [expectedPinnedSquaredJacobian_eq_invariant_of_row_norm_pos i x hRow]
    exact congrArg₂ expectedInvariantJacobian hx hv
  have hG (r : Site W ℓ) : Integrable (G r) (rowsLaw W ℓ) :=
    (integrable_deletedPinnedResidualJacobian_norm_sq i r x).const_mul _
  have hGSum : Integrable (fun y ↦ ∑ r, G r y) (rowsLaw W ℓ) :=
    integrable_finsetSum _ (fun r _ ↦ hG r)
  have hG₀ (y : BandRows W ℓ) : 0≤∑ r, G r y := by
    apply Finset.sum_nonneg
    intro r _
    unfold G
    exact mul_nonneg (div_nonneg (hμ _).le (by positivity)) (sq_nonneg _)
  have hPoint (y : BandRows W ℓ) :
      inverseOverlapAdjugateNumerator (matrixRegression (alignedVector a μ)
        (z • alignedVector a μ) (matrixFromRows y)-z • 1)=∑ r, G r y := by
    rw [← hv,← hx,matrixRegression_matrixFromRows]
    rw [inverseOverlapAdjugateNumerator_eq_cofactorSum _ i x
      (conditionedMatrix_mulVec_of_row_norm_pos v (x i • v) hRow y)]
    apply Finset.sum_congr rfl
    intro r _
    unfold G
    have hMass : blockMass v r.1=μ r.1 := by
      rw [hv,blockMass_alignedVector a μ r.1 (hμ _).le]
    rw [hMass,norm_deletedPinnedResidualJacobian_eq_cofactor]
  have hUtop : U≠⊤ := by
    unfold U
    rw [expectedPinnedSquaredJacobian_eq_determinantMoment]
    exact ENNReal.ofReal_ne_top
  have hI (r : Site W ℓ) :
      (∫ y, G r y ∂rowsLaw W ℓ)=(μ r.1/(W:ℝ))*∫ y, ‖(deletedPinnedResidualJacobian i r x y).det‖^2 ∂rowsLaw W ℓ :=
    integral_const_mul _ _
  have hExpected : (∫ y, ∑ r, G r y ∂rowsLaw W ℓ)≤4*U.toReal := by
    rw [integral_finsetSum _ (fun r _ ↦ hG r)]
    simp_rw [hI]
    exact aligned_expectedSquaredCofactor_le b a z hz μ hμ hb
  rw [← hD]
  unfold expectedInverseOverlapAdjugateNumerator
  rw [← rowsLaw_map_matrixFromRows,lintegral_map (measurable_inverseOverlapAdjugateNumerator_regression _ _)
    (measurable_matrixFromRows W ℓ)]
  simp_rw [hPoint]
  rw [← ofReal_integral_eq_lintegral_ofReal hGSum (ae_of_all _ hG₀)]
  refine (ENNReal.ofReal_le_ofReal hExpected).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_toReal hUtop]
  norm_num

/-- The estimate in Lemma 4.5 before dividing by the Kac–Rice normalizing
constant. The adjugate numerator includes the square Jacobian factor. -/
theorem expectedInverseOverlapAdjugateNumerator_le (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) (hz : ‖z‖≤1)
    (v : BandVector W ℓ) (hv : ∀ b, 0<blockMass v b) :
    expectedInverseOverlapAdjugateNumerator z v≤4*expectedInvariantJacobian z v := by
  let b : Fin ℓ := ⟨0,hℓ⟩
  let a : Fin W := ⟨0,hW⟩
  let m := blockMass v b
  let u : ℂ := ((Real.sqrt m:ℂ))⁻¹
  have hm : 0<m := hv _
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
    have hnorm : ‖u‖^2=m⁻¹ := by
      unfold u
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hms,inv_pow,Real.sq_sqrt hm.le]
    rw [hnorm]
    exact inv_mul_cancel₀ hm.ne'
  obtain ⟨V,hV,hV',hAlign⟩ := exists_diagonalBlock_mulVec_eq_aligned a (u • v)
  have hAlign' : diagonalBlockMatrix V *ᵥ (u • v)=alignedVector a μ := hAlign
  rw [← expectedInverseOverlapAdjugateNumerator_smul z hu v,← expectedInvariantJacobian_smul z hu v,
    ← expectedInverseOverlapAdjugateNumerator_diagonalBlock_mulVec z V hV hV',
    ← expectedInvariantJacobian_diagonalBlock_mulVec z V hV hV',hAlign']
  exact expectedInverseOverlapAdjugateNumerator_aligned_le b a z hz μ hμ hb

end NHBandPoisson
