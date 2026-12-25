module

public import NHBandPoisson.GinibreFrameClosingGaussianGraph

/-! The unrestricted cyclic complex Gaussian density is exactly the
quadratic energy of the real and imaginary shear-row components. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Kronecker

namespace NHBandPoisson

variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "I" => Fin k
local notation "S" => J × I
local notation "M" => Matrix I I ℂ

def ginibreCyclicShearRowEnergy (q : ℝ) (x : EuclideanSpace ℝ (S × Fin 2)) : ℝ :=
  2*∑ p : I × Fin 2, quadraticRingEnergy q (fun i ↦ x ((i,p.1),p.2))

theorem inv_ginibreCyclicComplexRowCovariance {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ)
    (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    (ginibreCyclicComplexRowCovariance n q W)⁻¹ =
      (W:ℂ) • ginibreCyclicComplexRowPrecision n q := by
  let H := ginibreCyclicComplexRowPrecision n q
  have hD : IsUnit H.det := by
    have h := Complex.ofRealHom.map_det (flatScorePrecision q (n+1))
    have hP := (posDef_flatScorePrecision hq hδ hδ' hBulk (n+1)).det_pos
    apply isUnit_iff_ne_zero.mpr
    exact h.symm ▸ Complex.ofReal_ne_zero.mpr hP.ne'
  apply Matrix.inv_eq_left_inv
  change ((W:ℂ) • H)*(((W⁻¹:ℝ):ℂ) • H⁻¹)=1
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    mul_inv_cancel₀ hW.ne',Complex.ofReal_one,one_smul,Matrix.mul_nonsing_inv _ hD]

private theorem inv_ginibreCyclicCovariance_kronecker (K : Matrix J J ℂ) (hK : K.PosDef) :
    (K ⊗ₖ (1:M))⁻¹=K⁻¹ ⊗ₖ (1:M) := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.mul_kronecker_mul,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit),Matrix.one_mul,Matrix.one_kronecker_one]

private theorem realification_ginibreCyclicComplexRowPrecision_apply (q : ℝ)
    (i j : J) (a b : I) (s t : Fin 2) :
    gaussianComplexMatrixRealification (ginibreCyclicComplexRowPrecision n q ⊗ₖ (1:M))
      ((i,a),s) ((j,b),t) =
      if a=b ∧ s=t then flatScorePrecision q (n+1) i j else 0 := by
  by_cases hab : a=b <;> by_cases hst : s=t <;>
    simp [gaussianComplexMatrixRealification,ginibreCyclicComplexRowPrecision,
      Matrix.kroneckerMap_apply,hab,hst]

private theorem realification_ginibreCyclicComplexRowPrecision_mulVec (q : ℝ)
    (x : EuclideanSpace ℝ (S × Fin 2)) (i : J) (a : I) (s : Fin 2) :
    (gaussianComplexMatrixRealification (ginibreCyclicComplexRowPrecision n q ⊗ₖ (1:M)) *ᵥ
      x.ofLp) ((i,a),s) =
      flatScoreLinear q (n+1) (fun j ↦ x ((j,a),s)) i := by
  rw [← flatScorePrecision_mulVec]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    realification_ginibreCyclicComplexRowPrecision_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_and,ite_mul]

theorem dotProduct_realification_ginibreCyclicComplexRowPrecision (q : ℝ)
    (x : EuclideanSpace ℝ (S × Fin 2)) :
    x ⬝ᵥ gaussianComplexMatrixRealification (ginibreCyclicComplexRowPrecision n q ⊗ₖ (1:M)) *ᵥ x =
      ginibreCyclicShearRowEnergy q x := by
  let h (p : I × Fin 2) (i : J) := x ((i,p.1),p.2)*
    flatScoreLinear q (n+1) (fun j ↦ x ((j,p.1),p.2)) i
  simp only [dotProduct,Fintype.sum_prod_type,realification_ginibreCyclicComplexRowPrecision_mulVec]
  change (∑ i, ∑ a : I, ∑ s : Fin 2, h (a,s) i)=_
  have he (p : I × Fin 2) :
      2*quadraticRingEnergy q (fun i ↦ x ((i,p.1),p.2))=∑ i, h p i := by
    unfold quadraticRingEnergy h
    ring
  rw [ginibreCyclicShearRowEnergy,Finset.mul_sum]
  simp_rw [he]
  exact (show (∑ i, ∑ a : I, ∑ s : Fin 2, h (a,s) i)=∑ i, ∑ p : I × Fin 2, h p i by
    simp only [Fintype.sum_prod_type]).trans Finset.sum_comm

theorem gaussianProperComplexDensity_cyclicRow_eq_weight {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ)
    (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (x : EuclideanSpace ℝ (S × Fin 2)) :
    let K := ginibreCyclicComplexRowCovariance n q W ⊗ₖ (1:M)
    gaussianProperComplexDensity K x = gaussianProperComplexDensity K 0*
      Real.exp (-W*ginibreCyclicShearRowEnergy q x) := by
  intro K
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hP : K.PosDef := hK.kronecker Matrix.PosDef.one
  rw [gaussianProperComplexDensity_zero]
  unfold gaussianProperComplexDensity
  rw [inv_gaussianProperComplexRealCovariance hP]
  change (Real.pi^Fintype.card S*K.det.re)⁻¹*Real.exp
      (-(x ⬝ᵥ ((2:ℝ) • gaussianComplexMatrixRealification K⁻¹) *ᵥ x)/2)=_
  have hKK : K⁻¹=(W:ℂ) • (ginibreCyclicComplexRowPrecision n q ⊗ₖ (1:M)) := by
    change (ginibreCyclicComplexRowCovariance n q W ⊗ₖ (1:M))⁻¹=_
    rw [inv_ginibreCyclicCovariance_kronecker _ hK,
      inv_ginibreCyclicComplexRowCovariance hq hδ hδ' hBulk hW,Matrix.smul_kronecker]
  rw [hKK,gaussianComplexMatrixRealification_real_smul,smul_smul,Matrix.smul_mulVec,
    dotProduct_smul,dotProduct_realification_ginibreCyclicComplexRowPrecision]
  congr 2
  ring

end NHBandPoisson
