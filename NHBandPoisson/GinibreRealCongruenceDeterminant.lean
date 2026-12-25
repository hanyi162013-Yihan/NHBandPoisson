module

public import NHBandPoisson.GinibreMatrixCongruenceDeterminant
public import NHBandPoisson.GinibreAngularRealCoordinates

/-! Complexification computes the determinant of real Hermitian congruence. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "I" => F × F
local notation "M" => Matrix F F ℂ

private theorem ginibreConj_add_div_two (a b : ℂ) (ha : conj a=b) (hb : conj b=a) :
    conj ((a+b)/2)=(a+b)/2 := by
  calc
    _ = conj (a+b)/conj (2:ℂ) := map_div₀ (starRingEnd ℂ) _ _
    _ = _ := by simp only [map_add,ha,hb,map_ofNat,add_comm]

private theorem ginibreConj_sub_div_twoI (a b : ℂ) (ha : conj a=b) (hb : conj b=a) :
    conj ((a-b)/(2*Complex.I))=(a-b)/(2*Complex.I) := by
  calc
    _ = conj (a-b)/conj (2*Complex.I) := map_div₀ (starRingEnd ℂ) _ _
    _ = _ := by
      simp only [map_sub,ha,hb,map_mul,map_ofNat,Complex.conj_I,mul_neg]
      rw [← neg_sub,neg_div_neg_eq]

theorem ginibreComplexHermitianReadout_conj (T : M) (hT : T.IsHermitian) (a : I) :
    conj (ginibreComplexHermitianReadout T a) = ginibreComplexHermitianReadout T a := by
  have h (i j : F) : conj (T j i)=T i j := by
    have h' := congrArg (fun A : M ↦ A i j) hT.eq
    exact h'
  obtain ⟨i,j⟩ := a
  rcases lt_trichotomy i j with hij|rfl|hij
  · simp only [ginibreComplexHermitianReadout,hij.ne,hij,ite_false,ite_true]
    exact ginibreConj_add_div_two (T i j) (T j i) (h j i) (h i j)
  · simpa [ginibreComplexHermitianReadout] using h i i
  · simp only [ginibreComplexHermitianReadout,hij.ne',not_lt_of_gt hij,ite_false]
    exact ginibreConj_sub_div_twoI (T j i) (T i j) (h i j) (h j i)

theorem ginibreComplexHermitianReadout_eq_ofReal (T : M) (hT : T.IsHermitian) (a : I) :
    (((ginibreHermitianCoordinateReadout k T a):ℝ):ℂ) = ginibreComplexHermitianReadout T a := by
  rw [ginibreHermitianCoordinateReadout_apply]
  exact Complex.conj_eq_iff_re.mp (ginibreComplexHermitianReadout_conj T hT a)

theorem ginibreHermitianCoordinateMap_readout_of_isHermitian (T : M) (hT : T.IsHermitian) :
    ginibreHermitianCoordinateMap k (ginibreHermitianCoordinateReadout k T)=T := by
  change ginibreComplexHermitianMatrix (fun i : I ↦ ((ginibreHermitianCoordinateReadout k T i : ℝ):ℂ))=T
  have h : (fun i : I ↦ ((ginibreHermitianCoordinateReadout k T i : ℝ):ℂ)) =
      ginibreComplexHermitianReadout T :=
    funext fun i ↦ ginibreComplexHermitianReadout_eq_ofReal T hT i
  rw [h,ginibreComplexHermitianMatrix_readout]

def ginibreRealHermitianCongruenceMatrix (T : M) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ginibreHermitianCoordinateReadout k
    (T*ginibreHermitianCoordinateMap k (Pi.single j 1)*Tᴴ) i

theorem det_ginibreRealHermitianCongruenceMatrix (T : M) :
    (ginibreRealHermitianCongruenceMatrix T).det=‖T.det‖^(2*k) := by
  let B := (Pi.basisFun ℂ I).map (ginibreComplexHermitianCoordinateEquiv k)
  have hBasis (j : I) : B j=ginibreHermitianCoordinateMap k (Pi.single j 1) := by
    rw [ginibreHermitianCoordinateMap_apply]
    change ginibreComplexHermitianMatrix ((Pi.basisFun ℂ I) j) = _
    rw [Pi.basisFun_apply]
    have h : (Pi.single j (1:ℂ) : I → ℂ) =
        fun i : I ↦ ((Pi.single j (1:ℝ) : I → ℝ) i : ℂ) := by
      funext i
      by_cases h : i=j <;> simp [h]
    rw [h,ginibreComplexHermitianMatrix_real]
  have hRepr (X : M) (i : I) : B.repr X i=ginibreComplexHermitianReadout X i := by
    dsimp only [B]
    rw [Module.Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr,
      ginibreComplexHermitianCoordinateEquiv_symm_apply]
  have hMat : (ginibreRealHermitianCongruenceMatrix T).map Complex.ofRealHom =
      LinearMap.toMatrix B B (ginibreComplexMatrixCongruence T) := by
    ext i j
    rw [LinearMap.toMatrix_apply,hRepr,hBasis]
    let X := ginibreHermitianCoordinateMap k (Pi.single j 1)
    have hX : X.IsHermitian := by
      dsimp only [X]
      rw [ginibreHermitianCoordinateMap_apply]
      exact isHermitian_ginibreHermitianRealCoordinates _
    have hY : (T*X*Tᴴ).IsHermitian := by
      change (T*X*Tᴴ)ᴴ=T*X*Tᴴ
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hX.eq,Matrix.mul_assoc]
    change (((ginibreHermitianCoordinateReadout k (T*X*Tᴴ) i):ℝ):ℂ) =
      ginibreComplexHermitianReadout (T*X*Tᴴ) i
    exact ginibreComplexHermitianReadout_eq_ofReal _ hY i
  apply Complex.ofReal_injective
  change Complex.ofRealHom (ginibreRealHermitianCongruenceMatrix T).det = _
  rw [RingHom.map_det]
  change ((ginibreRealHermitianCongruenceMatrix T).map Complex.ofRealHom).det = _
  rw [hMat,LinearMap.det_toMatrix,det_ginibreComplexMatrixCongruence]

end NHBandPoisson
