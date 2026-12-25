module

public import NHBandPoisson.CrossoverArcOrdinarySchurFrame
public import NHBandPoisson.CrossoverArcSchurFixedFrame
public import NHBandPoisson.GinibreBorderedDeterminantBound

/-! The determinant tilt cancels the denominators in the ordinary
cofactor products before conditional Gaussian Cauchy–Schwarz. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem continuous_crossoverArcAffineBorder_fromMatrix
    {T : Type*} [Fintype T] [DecidableEq T] (Q : Matrix T T ℂ) (z : ℂ) (j : T) (r : T→ℂ) :
    Continuous (fun A : Matrix T T ℂ ↦ ((A*Q-z • Q).updateCol j r).det) := by
  have h : Continuous (fun A : Matrix T T ℂ ↦ A*Q-z • Q) :=
    (continuous_id.matrix_mul (continuous_const (y:=Q))).sub continuous_const
  exact (h.matrix_updateCol j continuous_const).matrix_det

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

include d q

set_option maxHeartbeats 1500000 in
theorem norm_crossoverRankOneAffineBorder_unit (a : ℂ) (u : U) (x : Y) :
    ‖crossoverRankOneAffineBorder d q a a u (u.val.col (Sum.inl 0)) x‖=
      ‖crossoverRankOnePinnedDet d q a a (u,x)‖ := by
  let X : Matrix R R ℂ := crossoverRankOneRegressedMatrix d q a u x
  let K : Matrix R R ℂ := X*u.val-a • u.val
  let H : Matrix R R ℂ := u.valᴴ*K
  let j : R := Sum.inl 0
  let B := K.updateCol j (u.val.col j)
  have hH : H=u.valᴴ*X*u.val-a • (1:Matrix R R ℂ) := by
    unfold H K
    rw [Matrix.mul_sub,Matrix.mul_smul,complexUnitary_conjTranspose_mul,Matrix.mul_assoc]
  have hD : H.toBlocks₂₂=crossoverRankOnePinnedComplement d q a (u,x)-a • (1:Matrix (Fin m) (Fin m) ℂ) := by
    have hComp : (u.valᴴ*X*u.val).toBlocks₂₂=crossoverRankOnePinnedComplement d q a (u,x) :=
      schurFlagComplementColumns_compress u X
    rw [hH,← hComp]
    ext i j
    simp [Matrix.toBlocks₂₂,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  have hB : u.valᴴ*B=H.updateCol j (Pi.single j 1) := by
    change u.valᴴ*K.updateCol j (u.val.col j)=_
    rw [Matrix.mul_updateCol,← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,
      complexUnitary_conjTranspose_mul,Matrix.one_mulVec]
  have hBlock : H.updateCol j (Pi.single j 1)=
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) H.toBlocks₁₂ 0 H.toBlocks₂₂ := by
    ext i t
    rcases t with a'|t
    · have ht : a'=0 := Subsingleton.elim _ _
      subst a'
      rcases i with b'|i
      · have hi : b'=0 := Subsingleton.elim _ _
        subst b'
        simp [j]
      · simp [j]
    · rcases i with a'|i
      · simp [j,Matrix.toBlocks₁₂]
      · simp [j,Matrix.toBlocks₂₂]
  have hNorm : ‖u.valᴴ.det‖=1 := by
    rw [Matrix.det_conjTranspose,Complex.star_def,Complex.norm_conj]
    exact norm_det_complexUnitary_eq_one u
  change ‖B.det‖=_
  rw [← one_mul ‖B.det‖,← hNorm,← norm_mul,← Matrix.det_mul,hB,hBlock,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,hD]
  rfl

theorem crossoverArcOrdinarySchurCofactor_product_le_border
    (a : ℂ) (u : U) (x : Y) (g b : I→ℂ)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    let X := crossoverRankOneRegressedMatrix d q a u x
    let R₀ := X.submatrix d.symm d.symm-a • (1:M)
    let B (c : I→ℂ) := crossoverRankOneAffineBorder d q a a u (fun i ↦ c (d i)*u.val i (Sum.inl 0)) x
    ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,x)‖^2)*
      ENNReal.ofReal ‖crossoverArcOrdinaryPinCofactorRatio R₀ g*crossoverArcOrdinaryPinCofactorRatio R₀ b‖≤
      ENNReal.ofReal ‖B g*B b‖ := by
  intro X R₀ B
  let D := crossoverRankOneAffineBorder d q a a u (u.val.col (Sum.inl 0)) x
  have hNorm : ‖D‖=‖crossoverRankOnePinnedDet d q a a (u,x)‖ :=
    norm_crossoverRankOneAffineBorder_unit d q a u x
  have hR (c : I→ℂ) : crossoverArcOrdinaryPinCofactorRatio R₀ c=B c/D :=
    crossoverArcOrdinaryPinCofactorRatio_eq_rankOneAffineBorder_of_regularPivot d q a u x c hu
  rw [← hNorm,hR g,hR b]
  by_cases hD : D=0
  · simp [hD]
  · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul,norm_div,norm_div]
    have hp : ‖D‖≠0 := norm_ne_zero_iff.mpr hD
    rw [norm_mul]
    field_simp [hp]
    exact le_rfl

set_option maxHeartbeats 3000000 in
theorem measurable_crossoverRankOneAffineBorder_of_fixedFrame
    (a z : ℂ) (u : U) (r : R→ℂ) :
    Measurable (fun x : Y ↦ crossoverRankOneAffineBorder d q a z u r x) := by
  let X (x : Y) := crossoverRankOneRegressedMatrix d q a u x
  have hX : Measurable X := measurable_crossoverRankOneRegressedMatrix_fixedFrame d q a u
  have hT : Measurable (fun A : Matrix R R ℂ ↦ ((A*u.val-z • u.val).updateCol (Sum.inl 0) r).det) :=
    (continuous_crossoverArcAffineBorder_fromMatrix u.val z (Sum.inl 0) r).measurable
  change Measurable (fun x : Y ↦ ((X x*u.val-z • u.val).updateCol (Sum.inl 0) r).det)
  exact hT.comp hX

set_option maxHeartbeats 1600000 in
theorem lintegral_crossoverArcOrdinarySchurCofactor_product_le_borderMoments
    (σ : ℝ≥0) (a : ℂ) (u : U) (g b : I→ℂ) {w : Y→ℝ≥0∞} (hw : Measurable w)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    let μ := schurFlagRegressionSampleLaw S q σ
    let R₀ (x : Y) := (crossoverRankOneRegressedMatrix d q a u x).submatrix d.symm d.symm-a • (1:M)
    let B (c : I→ℂ) (x : Y) := crossoverRankOneAffineBorder d q a a u (fun i ↦ c (d i)*u.val i (Sum.inl 0)) x
    (∫⁻ x,w x*(ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,x)‖^2)*
      ENNReal.ofReal ‖crossoverArcOrdinaryPinCofactorRatio (R₀ x) g*
        crossoverArcOrdinaryPinCofactorRatio (R₀ x) b‖) ∂μ)≤
      (∫⁻ x,w x*ENNReal.ofReal (‖B g x‖^2) ∂μ)^(1/2:ℝ)*
      (∫⁻ x,w x*ENNReal.ofReal (‖B b x‖^2) ∂μ)^(1/2:ℝ) := by
  intro μ R₀ B
  let H (c : I→ℂ) (x : Y) := ENNReal.ofReal ‖B c x‖
  have hH (c : I→ℂ) : Measurable (H c) :=
    (measurable_crossoverRankOneAffineBorder_of_fixedFrame d q a a u
      (fun i ↦ c (d i)*u.val i (Sum.inl 0))).norm.ennreal_ofReal
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hp := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity w) h₂
    (hH g).aemeasurable (hH b).aemeasurable
  have hSq (c : I→ℂ) : (∫⁻ x,(H c x)^(2:ℝ) ∂μ.withDensity w)=
      ∫⁻ x,w x*ENNReal.ofReal (‖B c x‖^2) ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (g:=fun x ↦ (H c x)^(2:ℝ)) hw ((hH c).pow_const _)]
    simp only [H,Pi.mul_apply,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2),
      Real.rpow_two]
  rw [hSq g,hSq b] at hp
  have hP : (∫⁻ x,w x*(H g x*H b x) ∂μ)≤
      (∫⁻ x,w x*ENNReal.ofReal (‖B g x‖^2) ∂μ)^(1/2:ℝ)*
        (∫⁻ x,w x*ENNReal.ofReal (‖B b x‖^2) ∂μ)^(1/2:ℝ) := by
    have h := lintegral_withDensity_eq_lintegral_mul μ
      (g:=fun x ↦ H g x*H b x) hw ((hH g).mul (hH b))
    exact h.symm.le.trans hp
  refine (lintegral_mono (fun x ↦ mul_le_mul' le_rfl ?_)).trans hP
  change _≤ENNReal.ofReal ‖B g x‖*ENNReal.ofReal ‖B b x‖
  rw [← ENNReal.ofReal_mul (norm_nonneg _),← norm_mul]
  exact crossoverArcOrdinarySchurCofactor_product_le_border d q a u x g b hu

end NHBandPoisson
