module

public import NHBandPoisson.GinibreHaarPolynomialRedistribution
public import NHBandPoisson.GinibreSupportedFlagFactors

/-! The ordinary and special determinants are polynomials in the two formal polar arguments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {L k m n : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "T" => Fin m
local notation "A" => Matrix T T ℂ
local notation "V" => GinibrePolarVariable L k

def ginibreFormalSpecialMatrix {C : Type*} [CommRing C] (φ : ℂ →+* C)
    (D : A) (z : F → ℂ) (E B : J → A) (x y : J → Matrix F F C) :
    Matrix (GinibreDualityFlavorIndex m k) (GinibreDualityFlavorIndex m k) C :=
  Matrix.fromBlocks
    ((Matrix.blockDiagonal (fun a ↦ z a • (1 : A) - D)).map φ)
    (Matrix.of (fun p q : T × F ↦ -∑ i, φ (E i p.1 q.1) * x i p.2 q.2))
    (Matrix.of (fun p q : T × F ↦ ∑ i, φ (B i p.1 q.1) * y i p.2 q.2))
    ((Matrix.blockDiagonal (fun a ↦ (z a • (1 : A) - D)ᴴ)).map φ)

def ginibreFormalOrdinaryMatrix {C : Type*} [CommRing C] (φ : ℂ →+* C)
    (z : F → ℂ) (w : J → ℂ) (i : J) (x y : J → Matrix F F C) :
    Matrix (F ⊕ F) (F ⊕ F) C :=
  Matrix.fromBlocks ((Matrix.diagonal z).map φ) (-x i)
    (Matrix.of (fun a b ↦ ∑ j, φ (w j) * y j a b))
    ((Matrix.diagonal (fun a ↦ conj (z a))).map φ)

def ginibreFormalFactoredDeterminant {C : Type*} [CommRing C] (φ : ℂ →+* C)
    (D : A) (z : F → ℂ) (E B : J → A) (w : J → J → ℂ)
    (n : ℕ) (x y : J → Matrix F F C) : C :=
  (ginibreFormalSpecialMatrix φ D z E B x y).det *
    ∏ i : J, (ginibreFormalOrdinaryMatrix φ z (fun j ↦ w j i) i x y).det^n

private theorem map_ginibreFormalSpecialMatrix {C C' : Type*} [CommRing C] [CommRing C']
    (φ : ℂ →+* C) (τ : C →+* C') (D : A) (z : F → ℂ) (E B : J → A)
    (x y : J → Matrix F F C) :
    (ginibreFormalSpecialMatrix φ D z E B x y).map τ =
      ginibreFormalSpecialMatrix (τ.comp φ) D z E B (fun i ↦ (x i).map τ) (fun i ↦ (y i).map τ) := by
  ext (p|p) (q|q) <;>
    simp only [ginibreFormalSpecialMatrix,Matrix.map_apply,Matrix.of_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      map_neg,map_sum,map_mul,RingHom.comp_apply]

private theorem map_ginibreFormalOrdinaryMatrix {C C' : Type*} [CommRing C] [CommRing C']
    (φ : ℂ →+* C) (τ : C →+* C') (z : F → ℂ) (w : J → ℂ) (i : J) (x y : J → Matrix F F C) :
    (ginibreFormalOrdinaryMatrix φ z w i x y).map τ =
      ginibreFormalOrdinaryMatrix (τ.comp φ) z w i (fun i ↦ (x i).map τ) (fun i ↦ (y i).map τ) := by
  ext (p|p) (q|q) <;>
    simp only [ginibreFormalOrdinaryMatrix,Matrix.map_apply,Matrix.of_apply,Matrix.neg_apply,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      map_neg,map_sum,map_mul,RingHom.comp_apply]

private theorem map_ginibreFormalFactoredDeterminant {C C' : Type*} [CommRing C] [CommRing C']
    (φ : ℂ →+* C) (τ : C →+* C') (D : A) (z : F → ℂ) (E B : J → A) (w : J → J → ℂ)
    (n : ℕ) (x y : J → Matrix F F C) :
    τ (ginibreFormalFactoredDeterminant φ D z E B w n x y) =
      ginibreFormalFactoredDeterminant (τ.comp φ) D z E B w n
        (fun i ↦ (x i).map τ) (fun i ↦ (y i).map τ) := by
  simp only [ginibreFormalFactoredDeterminant,map_mul,map_prod,map_pow,RingHom.map_det,RingHom.mapMatrix_apply,
    map_ginibreFormalSpecialMatrix,map_ginibreFormalOrdinaryMatrix]

def ginibreFactoredDeterminantPolynomial
    (D : A) (z : F → ℂ) (E B : J → A) (w : J → J → ℂ) (n : ℕ) : MvPolynomial V ℂ :=
  ginibreFormalFactoredDeterminant MvPolynomial.C D z E B w n
    (fun i ↦ Matrix.of (fun a b ↦ MvPolynomial.X (true,(i,(a,b)))))
    (fun i ↦ Matrix.of (fun a b ↦ MvPolynomial.X (false,(i,(a,b)))))

theorem eval_ginibreFactoredDeterminantPolynomial
    (D : A) (z : F → ℂ) (E B : J → A) (w : J → J → ℂ) (n : ℕ) (x y : J → M) :
    MvPolynomial.eval (ginibrePolarPolynomialValues x y)
        (ginibreFactoredDeterminantPolynomial D z E B w n) =
      ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n x y := by
  let ev := MvPolynomial.eval (ginibrePolarPolynomialValues x y)
  have hC : ev.comp MvPolynomial.C = RingHom.id ℂ := by
    ext a
    exact MvPolynomial.eval_C _
  have hx (i : J) :
      (Matrix.of (fun a b ↦ MvPolynomial.X (true,(i,(a,b))))).map ev = x i := by
    ext a b
    simp [ev,ginibrePolarPolynomialValues]
  have hy (i : J) :
      (Matrix.of (fun a b ↦ MvPolynomial.X (false,(i,(a,b))))).map ev = y i := by
    ext a b
    simp [ev,ginibrePolarPolynomialValues]
  unfold ginibreFactoredDeterminantPolynomial
  change ev _ = _
  rw [map_ginibreFormalFactoredDeterminant,hC]
  simp_rw [hx,hy]

theorem ginibreFormalFactoredDeterminant_fromDiagonalArguments
    (D : A) (z : F → ℂ) (E B : J → A) (w : J → J → ℂ) (n : ℕ)
    (ξ : J × (F × F) → ℂ) :
    ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n
        (fun i ↦ Matrix.of (fun a b ↦ ξ (i,(a,b))))
        (fun i ↦ Matrix.of (fun a b ↦ conj (ξ (i,(b,a))))) =
      (ginibreDualityFlavorCovarianceMatrix D z E B ξ).det *
        ∏ i : J, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ w j i) i ξ).det^n := by
  have hE :
      ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B
        (fun i ↦ Matrix.of (fun a b ↦ ξ (i,(a,b))))
        (fun i ↦ Matrix.of (fun a b ↦ conj (ξ (i,(b,a))))) =
      ginibreDualityFlavorCovarianceMatrix D z E B ξ := rfl
  have hO (i : J) :
      ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ w j i) i
        (fun i ↦ Matrix.of (fun a b ↦ ξ (i,(a,b))))
        (fun i ↦ Matrix.of (fun a b ↦ conj (ξ (i,(b,a))))) =
      ginibreOrdinaryCoordinateMatrix z (fun j ↦ w j i) i ξ := rfl
  simp only [ginibreFormalFactoredDeterminant,hE,hO]

/-- The full factored determinant, including all special and ordinary powers,
is unchanged by redistribution of the two formal polar arguments under Haar integration. -/
theorem integral_ginibreFormalFactoredDeterminant_redistribution
    (D : A) (z : F → ℂ) (E B : J → A) (w : J → J → ℂ)
    (T₀ : J → M) (hT : ∀ i, (T₀ i).PosDef) (n : ℕ) :
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    (∫ U : J → ComplexUnitary F,
      ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n
        (fun i ↦ T₀ i*(U i).val) (fun i ↦ (U i).valᴴ*T₀ i) ∂μ) =
      ∫ U : J → ComplexUnitary F,
        ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n
          (fun i ↦ T₀ i*T₀ i*(U i).val) (fun i ↦ (U i).valᴴ) ∂μ := by
  have h := integral_ginibrePolarPolynomial_redistribution T₀ hT
    (ginibreFactoredDeterminantPolynomial D z E B w n)
  simpa only [eval_ginibreFactoredDeterminantPolynomial] using h

end NHBandPoisson
