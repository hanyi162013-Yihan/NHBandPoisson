module

public import NHBandPoisson.GinibreFlatRadialMoment

/-! The flat compact angular integral separated from its independent radial factors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate NNReal

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => J × (F × F) → ℂ

def ginibreFlatPolarProduct {R : Type*} [CommRing R]
    (c : R) (n : ℕ) (x y : J → Matrix F F R) : R :=
  (c • ∑ i, y i).det^(n*L)*(∏ i, (x i).det^n)

theorem det_ginibreSignedOffDiagonal (A B : M) :
    (Matrix.fromBlocks (0:M) (-A) B (0:M)).det=A.det*B.det := by
  let Flip : Matrix (F ⊕ F) (F ⊕ F) ℂ := Matrix.fromBlocks (0:M) (-1:M) 1 0
  let T : Matrix (F ⊕ F) (F ⊕ F) ℂ := Matrix.fromBlocks (1:M) (-1:M) 0 1
  let S : Matrix (F ⊕ F) (F ⊕ F) ℂ := Matrix.fromBlocks (1:M) 0 1 1
  have hF : T*S*T=Flip := by
    simp [T,S,Flip,Matrix.fromBlocks_multiply]
  have ht : T.det=1 := by unfold T; rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  have hs : S.det=1 := by unfold S; rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  have hd : Flip.det=1 := by rw [← hF,Matrix.det_mul,Matrix.det_mul,ht,hs,mul_one,mul_one]
  have hm : Flip*Matrix.fromBlocks B 0 0 A=Matrix.fromBlocks 0 (-A) B 0 := by
    simp [Flip,Matrix.fromBlocks_multiply]
  rw [← hm,Matrix.det_mul,hd,one_mul,Matrix.det_fromBlocks_zero₂₁,mul_comm]

private theorem ginibreFormalFactoredDeterminant_emptySpecial
    (n : ℕ) (x y : J → M) :
    ginibreFormalFactoredDeterminant (RingHom.id ℂ) (0:Matrix (Fin 0) (Fin 0) ℂ)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (L:ℂ)⁻¹) n x y =
      ginibreFlatPolarProduct (L:ℂ)⁻¹ n x y := by
  have hOrd (i : J) :
      ginibreFormalOrdinaryMatrix (RingHom.id ℂ) (fun _ ↦ 0) (fun _ ↦ (L:ℂ)⁻¹) i x y =
        Matrix.fromBlocks (0:M) (-x i) ((L:ℂ)⁻¹ • ∑ j, y j) (0:M) := by
    ext (a|a) (b|b) <;>
      simp [ginibreFormalOrdinaryMatrix,Matrix.smul_apply,Matrix.sum_apply,Finset.mul_sum]
  simp only [ginibreFormalFactoredDeterminant,Matrix.det_isEmpty,one_mul,hOrd,
    det_ginibreSignedOffDiagonal,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ginibreFlatPolarProduct,pow_mul]
  rw [mul_comm]

def ginibreFlatCompactNormalization (L k n : ℕ) : ℂ :=
  ∫ u : Fin L → ComplexUnitary (Fin k),
    ginibreFlatPolarProduct (L:ℂ)⁻¹ n (fun i ↦ (u i).val) (fun i ↦ (u i).valᴴ)
      ∂Measure.pi (fun _ : Fin L ↦ complexUnitaryHaar (Fin k))

def ginibreFlatGaussianProduct (L k n : ℕ) (g : Fin L × (Fin k × Fin k) → ℂ) : ℂ :=
  ginibreFlatPolarProduct (L:ℂ)⁻¹ n (fun i ↦ Matrix.of (fun a b ↦ g (i,(a,b))))
    (fun i ↦ Matrix.of (fun a b ↦ conj (g (i,(b,a)))))

theorem integrable_ginibreFlatGaussianProduct (L k n : ℕ) :
    Integrable (ginibreFlatGaussianProduct L k n) (Measure.pi (fun _ ↦ circularGaussian (1/2))) := by
  let e := (Equiv.refl (Fin L)).prodCongr (Equiv.prodComm (Fin k) (Fin k))
  let P := ginibreFactoredDeterminantPolynomial (0:Matrix (Fin 0) (Fin 0) ℂ)
    (fun _ : Fin k ↦ 0) (fun _ : Fin L ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (L:ℂ)⁻¹) n
  have h := integrable_circularGaussianMixedPolynomial (fun _ ↦ 1/2) e P
  apply h.congr
  filter_upwards with g
  have hg : circularGaussianMixedCoordinates e g =
      ginibrePolarPolynomialValues
        (fun i ↦ Matrix.of (fun a b ↦ g (i,(a,b))))
        (fun i ↦ Matrix.of (fun a b ↦ conj (g (i,(b,a))))) := by
    funext p
    rcases p with ⟨b,i,a,j⟩
    cases b <;> rfl
  rw [hg]
  unfold P
  rw [eval_ginibreFactoredDeterminantPolynomial]
  exact ginibreFormalFactoredDeterminant_emptySpecial n _ _

theorem integral_ginibreFlatGaussian_eq_radial_mul_compact (L k n : ℕ) :
    (∫ g : Fin L × (Fin k × Fin k) → ℂ, ginibreFlatGaussianProduct L k n g
       ∂Measure.pi (fun _ ↦ circularGaussian (1/2))) =
      (ginibreFlatFactorialMoment n k:ℂ)^L*ginibreFlatCompactNormalization L k n := by
  let D : Matrix (Fin 0) (Fin 0) ℂ := 0
  let z : Fin k → ℂ := 0
  let E : Fin L → Matrix (Fin 0) (Fin 0) ℂ := 0
  let w : Fin L → Fin L → ℂ := fun _ _ ↦ (L:ℂ)⁻¹
  have hCoord (g : Fin L × (Fin k × Fin k) → ℂ) :
      (ginibreDualityFlavorCovarianceMatrix D z E E g).det *
        (∏ i : Fin L, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ w j i) i g).det^n) =
        ginibreFlatGaussianProduct L k n g := by
    rw [← ginibreFormalFactoredDeterminant_fromDiagonalArguments D z E E w n g]
    exact ginibreFormalFactoredDeterminant_emptySpecial n _ _
  have h := integral_ginibreFactoredGaussian_eq_redistributed
    1 (by norm_num) D z E E w n
  simp only [NNReal.coe_one,ginibreScaledWishartLaw_one,mul_one] at h
  simp_rw [hCoord] at h
  have hP (R : Fin L → Matrix (Fin k) (Fin k) ℂ) (u : Fin L → ComplexUnitary (Fin k)) :
      ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E E w n
        (fun i ↦ R i*(u i).val) (fun i ↦ (u i).valᴴ) =
        ginibreFlatPolarProduct (L:ℂ)⁻¹ n
          (fun i ↦ R i*(u i).val) (fun i ↦ (u i).valᴴ) :=
    ginibreFormalFactoredDeterminant_emptySpecial n _ _
  simp_rw [hP] at h
  rw [one_div,h]
  have hF (R : Fin L → Matrix (Fin k) (Fin k) ℂ) (u : Fin L → ComplexUnitary (Fin k)) :
      ginibreFlatPolarProduct (L:ℂ)⁻¹ n
        (fun i ↦ R i*(u i).val) (fun i ↦ (u i).valᴴ) =
        (∏ i, (R i).det^n)*ginibreFlatPolarProduct (L:ℂ)⁻¹ n
          (fun i ↦ (u i).val) (fun i ↦ (u i).valᴴ) := by
    simp only [ginibreFlatPolarProduct,Matrix.det_mul,mul_pow,Finset.prod_mul_distrib]
    ring
  simp_rw [hF,integral_const_mul]
  change (∫ R, (∏ i, (R i).det^n)*ginibreFlatCompactNormalization L k n
    ∂(Measure.pi fun _ : Fin L ↦ complexWishartLaw k k))=_
  rw [integral_mul_const,integral_fintype_prod_eq_prod (fun (_ : Fin L) (R : Matrix (Fin k) (Fin k) ℂ) ↦ R.det^n)]
  simp only [integral_complexWishartLaw_square_det_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end NHBandPoisson
