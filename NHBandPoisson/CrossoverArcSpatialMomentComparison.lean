module

public import NHBandPoisson.CrossoverArcSpatialCofactorReadout
public import NHBandPoisson.CrossoverArcSpatialSchurReadout
public import NHBandPoisson.CrossoverArcOrdinaryPalmMoments

/-! Products of ordinary Palm cofactor marks are bounded by products
of spatial Schur borders, with the appropriate spatial pin density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem lintegral_crossoverArcOrdinaryRootSum_cofactorProduct_le_spatialBorders
    {l k m n : ℕ} (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) {ε : ℂ} (hε : ε≠0)
    (δ f g : ℂ→Site (1+k) (l+1)→ℂ) (ψ : ℂ→ℝ≥0∞)
    (hδ : ∀ i,Measurable (fun z ↦ δ z i))
    (hf : ∀ i,Measurable (fun z ↦ f z i)) (hg : ∀ i,Measurable (fun z ↦ g z i))
    (hψ : Measurable ψ) :
    let d := schurFlagRingLayout h hm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let M := BandMatrix (1+k) (l+1)
    let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    let b (a : ℂ) (i : Fin 1⊕Fin m) := a-δ (a/ε) (d i)
    let B (a : ℂ) (u : ComplexUnitary (Fin 1⊕Fin m)) (v : ℂ→Site (1+k) (l+1)→ℂ)
        (x : SchurFlagSplitRows S q) :=
      crossoverRankOneSpatialBorder d q (b a) (b a) u (fun i ↦ v (a/ε) (d i)*u.val i (Sum.inl 0)) x
    (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε X),
      let A := X-(ε*(z:ℂ)) • (1:M)
      crossoverArcOrdinaryPinLikelihood (δ z) X *
        (ψ z * ENNReal.ofReal (‖crossoverArcOrdinaryPinCofactorRatio A (f z)‖*
          ‖crossoverArcOrdinaryPinCofactorRatio A (g z)‖))) ∂matrixLaw (1+k) (l+1))≤
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
        ∫⁻ a : ℂ,∫⁻ u : ComplexUnitary (Fin 1⊕Fin m),crossoverArcSchurSpatialPinDensity d q γ (b a) u*
          ∫⁻ x,ψ (a/ε)*ENNReal.ofReal (‖B a u f x‖*‖B a u g x‖) ∂schurFlagRegressionSampleLaw S q γ
          ∂complexUnitaryHaar (Fin 1⊕Fin m) := by
  intro d S q M γ b B
  let R := Fin 1⊕Fin m
  let C (v : ℂ→Site (1+k) (l+1)→ℂ) (p : M × ℂ) :=
    crossoverArcOrdinaryPinCofactorRatio (p.1-(ε*p.2) • (1:M)) (v p.2)
  let F (p : M × ℂ) := ψ p.2*ENNReal.ofReal (‖C f p‖*‖C g p‖)
  have hF : Measurable F := (hψ.comp measurable_snd).mul
    (((measurable_crossoverArcOrdinaryPinCofactorRatio ε f hf).norm.mul
      (measurable_crossoverArcOrdinaryPinCofactorRatio ε g hg).norm).ennreal_ofReal)
  have hEq := lintegral_crossoverArcOrdinaryRootSum_with_diagLikelihood_eq_spatialSchur h hm hε δ hδ F hF
  refine hEq.le.trans (mul_le_mul' le_rfl (lintegral_mono fun a ↦ ?_))
  apply lintegral_mono_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
  refine mul_le_mul' le_rfl (lintegral_mono fun x ↦ ?_)
  let X := crossoverRankOneSpatialRegressedMatrix d q (b a) u x
  let Z := X+Matrix.diagonal (fun i : R ↦ δ (a/ε) (d i))
  let A := X-Matrix.diagonal (b a)
  have hZ : Z-a • (1:Matrix R R ℂ)=A := by
    have hD : Matrix.diagonal (b a)=a • (1:Matrix R R ℂ)-
        Matrix.diagonal (fun i : R ↦ δ (a/ε) (d i)) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [b,Matrix.smul_apply]
      · simp [Matrix.diagonal_apply_ne _ hij,Matrix.smul_apply,Matrix.one_apply_ne hij]
    unfold Z A
    rw [hD]
    abel
  have hSite : Z.submatrix d.symm d.symm-(ε*(a/ε)) • (1:M)=A.submatrix d.symm d.symm := by
    rw [mul_comm ε,div_mul_cancel₀ a hε,← hZ]
    have hOne : (1:Matrix R R ℂ).submatrix d.symm d.symm=(1:M) :=
      Matrix.submatrix_one_equiv _
    have hSub : (Z-a • (1:Matrix R R ℂ)).submatrix d.symm d.symm=
        Z.submatrix d.symm d.symm-a • (1:Matrix R R ℂ).submatrix d.symm d.symm := rfl
    rw [hSub,hOne]
  have hComp :
      (schurFlagComplementColumns u)ᴴ*A*schurFlagComplementColumns u=
      (schurFlagComplementColumns u)ᴴ*Z*schurFlagComplementColumns u-a • (1:Matrix (Fin m) (Fin m) ℂ) := by
    have hGram := schurFlagComplementColumns_compress u (1:Matrix R R ℂ)
    simp only [Matrix.mul_one,complexUnitary_conjTranspose_mul] at hGram
    have hOne : (1:Matrix R R ℂ).toBlocks₂₂=(1:Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      simp [Matrix.toBlocks₂₂,Matrix.one_apply]
    rw [← hZ,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      ← hGram,hOne]
  change ENNReal.ofReal (‖((schurFlagComplementColumns u)ᴴ*Z*schurFlagComplementColumns u-
    a • (1:Matrix (Fin m) (Fin m) ℂ)).det‖^2)*F (Z.submatrix d.symm d.symm,a/ε)≤_
  rw [← hComp]
  unfold F C
  dsimp only
  rw [hSite,← mul_left_comm]
  exact mul_le_mul' le_rfl (crossoverArcSpatialCofactor_product_le_border d q (b a) u x
    (f (a/ε)) (g (a/ε)) hu)

end NHBandPoisson
