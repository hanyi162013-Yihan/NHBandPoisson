module

public import NHBandPoisson.GinibreConeSimplexDisintegration
public import NHBandPoisson.SchurFlagConeAction

/-! Multiplying the reciprocal Haar covariance by an invariant frame
weight has the exact simplex integral and Wishart constants. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {k l m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => Matrix R (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem schurFlagRingBlockMass_mul_right {W : ℕ} (d : R≃Site W (l+1))
    (V₀ : V) (S : M) (i : J) :
    schurFlagRingBlockMass d (V₀*S) i=Sᴴ*schurFlagRingBlockMass d V₀ i*S := by
  unfold schurFlagRingBlockMass flagConstraintCovariance
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem measurable_schurFlagRingBlockMass_field {W : ℕ} (d : R≃Site W (l+1)) :
    Measurable (fun V₀ : V ↦ fun i : J ↦ schurFlagRingBlockMass d V₀ i) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold schurFlagRingBlockMass flagConstraintCovariance
  exact ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id).measurable

set_option maxHeartbeats 2200000 in
theorem lintegral_schurFlagHaarCovarianceReciprocal_weighted_eq_simplex
    (p : ℕ) (d : R≃Site (k+p) (l+1)) (hL : 3≤l+1)
    (g : (J→M)→ℝ≥0∞) (hg : Measurable g)
    (hInv : ∀ (S : M), S.det≠0 → ∀ A : J→M, g (fun i ↦ Sᴴ*A i*S)=g A) :
    let W := k+p
    let N := W*(l+1)
    let C := (complexWishartDensityConstant k p)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    (∫⁻ u,schurFlagHaarCovarianceReciprocal d u*
        g (fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i) ∂complexUnitaryHaar R) =
      C*ginibreConeSimplexPartition (fun A ↦ schurFlagConeActionWeight W A*g A) := by
  intro W N C
  let B (V₀ : V) := fun i : J ↦ schurFlagRingBlockMass d V₀ i
  let f (V₀ : V) := schurFlagGaussianCovarianceReciprocal d V₀*g (B V₀)
  let F (A : J→M) := schurFlagWishartCovarianceReciprocal W A*g A
  have hf : Measurable f := (measurable_schurFlagGaussianCovarianceReciprocal d).mul
    (hg.comp (measurable_schurFlagRingBlockMass_field d))
  have hF : Measurable F := (measurable_schurFlagWishartCovarianceReciprocal W (l+1) k).mul hg
  have hRight (V₀ : V) (T : M) (_ : T.IsUpperTriangular) (hT : T.det≠0) :
      f (V₀*T)=f V₀ := by
    unfold f B
    rw [schurFlagGaussianCovarianceReciprocal_mul_right d V₀ T hT]
    simp only [schurFlagRingBlockMass_mul_right,hInv T hT]
  have hH := lintegral_gaussianColumns_eq_haarFlag (σ:=1/2) (by norm_num) f hf hRight
  have hHaar : (∫⁻ u,schurFlagHaarCovarianceReciprocal d u*g (B (schurFlagUnitaryColumns u))
      ∂complexUnitaryHaar R) = ∫⁻ V₀,f V₀ ∂circularGaussianRowArrayLaw R (Fin k) (1/2) := by
    rw [hH]
    apply lintegral_congr
    intro u
    unfold f schurFlagGaussianCovarianceReciprocal schurFlagHaarCovarianceReciprocal
    rw [schurFlagUnitaryColumns_gram,Matrix.det_one,Complex.one_re,one_pow,one_div]
  rw [hHaar]
  unfold f
  simp_rw [schurFlagGaussianCovarianceReciprocal_eq_wishart hL d]
  change (∫⁻ V₀,F (B V₀) ∂circularGaussianRowArrayLaw R (Fin k) (1/2))=_
  rw [(measurePreserving_schurFlagGaussianBlockMasses d).lintegral_comp hF,
    lintegral_complexWishart_field_eq_weighted_cone (l+1) k p F hF]
  let μ := Measure.pi (fun _ : J ↦ hermitianConeMeasure k)
  let S (xs : J→X) := fun i ↦ hermitianMatrixOfCoordinates (xs i)
  let H (A : J→M) := schurFlagConeActionWeight W A*g A
  let D := (complexWishartDensityConstant k p)^(l+1)
  have hD : D≠⊤ := ENNReal.pow_ne_top (complexWishartDensityConstant_ne_top _ _)
  have hHmeas : Measurable H := (measurable_schurFlagConeActionWeight W).mul hg
  have hCong (T : M) (hT : T.PosDef) (A : J→M) (hA : ∀ i,(A i).PosDef) :
      H (fun i ↦ T*A i*Tᴴ)=H A := by
    unfold H
    rw [schurFlagConeActionWeight_congruence hT W A hA]
    simpa only [hT.isHermitian.eq] using congrArg (schurFlagConeActionWeight W A*·)
      (hInv T ((Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit).ne_zero A)
  have hPoint : ∀ᵐ xs : J→X ∂μ,
      (∏ i,complexWishartDensityConstant k p*complexWishartConeWeight W (S xs i))*F (S xs) =
        D*(complexWishartConeWeight N (∑ i,S xs i)*H (S xs)) := by
    filter_upwards [ae_hermitianConeMeasure_pi_posDef (l+1) k] with xs hx
    unfold F H D
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      mul_assoc,← mul_assoc (∏ i,complexWishartConeWeight W (S xs i)),
      schurFlagWishartCovarianceReciprocal_mul_coneWeights W _ hx]
    ac_rfl
  rw [lintegral_congr_ae hPoint,lintegral_const_mul' _ _ hD,
    lintegral_ginibreConeSimplex_disintegration N hHmeas hCong]
  have hN : k≤N := (Nat.le_add_right k p).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hMass := lintegral_complexWishartConeWeight_eq_inv k (N-k)
  rw [Nat.add_sub_of_le hN] at hMass
  rw [hMass]
  unfold C
  rw [mul_assoc]

end NHBandPoisson
