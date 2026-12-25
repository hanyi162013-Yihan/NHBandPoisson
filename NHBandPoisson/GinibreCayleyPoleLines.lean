module

public import NHBandPoisson.GinibreCayleyTranslationDifference
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots

/-! Each real scalar line in the Hermitian coordinates meets only finitely many Cayley poles. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem isUnit_det_ginibreCayleyTranslationQ_imaginaryShift (V : U) (H : M) (hH : H.IsHermitian) :
    IsUnit (ginibreCayleyTranslationQ V (H+Complex.I • (1:M))).det := by
  let K := H+Complex.I • (1:M)
  let D := ginibreCayleyDenominator K
  let N := ginibreCayleyNumerator K
  let W := V.val*N
  let Q := ginibreCayleyTranslationQ V K
  let P := ginibreCayleyTranslationP V K
  have hI : Complex.I*Complex.I= -1 := Complex.I_mul_I
  have hH' : (Complex.I • H : M)ᴴ= -(Complex.I • H) := by
    rw [Matrix.conjTranspose_smul,hH.eq,Complex.star_def,Complex.conj_I,neg_smul]
  have hD : D=(2:ℂ) • (1:M)-Complex.I • H := by
    unfold D K ginibreCayleyDenominator
    rw [smul_add,smul_smul,hI,neg_one_smul]
    module
  have hN : N=Complex.I • H := by
    unfold N K ginibreCayleyNumerator
    rw [smul_add,smul_smul,hI,neg_one_smul]
    abel
  have hDiff : Dᴴ*D-Nᴴ*N=(4:ℂ) • (1:M) := by
    rw [hD,hN,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      hH',sub_neg_eq_add]
    have htwo : (star (2:ℂ))=2 := by simp
    rw [htwo]
    have htwo' : (2:ℂ) • (1:M)=1+1 := by module
    rw [htwo']
    generalize (Complex.I • H : M)=X
    calc
      _ = (1:M)+1+1+1 := by noncomm_ring
      _ = _ := by module
  have hV : V.valᴴ*V.val=1 := Unitary.star_mul_self_of_mem V.property
  have hW : Wᴴ*W=Nᴴ*N := by
    unfold W
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Nᴴ*(V.valᴴ*V.val)*N := by noncomm_ring
      _ = _ := by rw [hV,Matrix.mul_one]
  have hPair : Qᴴ*P+Pᴴ*Q=(-8:ℂ) • (1:M) := by
    change (W+D)ᴴ*(W-D)+(W-D)ᴴ*(W+D)=_
    have h : (W+D)ᴴ*(W-D)+(W-D)ᴴ*(W+D)=(2:ℂ) • (Wᴴ*W-Dᴴ*D) := by
      simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,
        Matrix.mul_add,Matrix.mul_sub]
      module
    rw [h,hW,← neg_sub,hDiff,smul_neg,smul_smul]
    norm_num
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨v,hv,hQv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  change Q *ᵥ v=0 at hQv
  have hZero : star v ⬝ᵥ ((Qᴴ*P+Pᴴ*Q) *ᵥ v)=0 := by
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hQv,Matrix.mulVec_zero,
      add_zero,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,hQv,star_zero,zero_dotProduct]
  rw [hPair,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul] at hZero
  exact hv (dotProduct_star_self_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (by norm_num)))

theorem ginibreCayleyTranslationQ_line (V : U) (H : M) (t : ℂ) :
    ginibreCayleyTranslationQ V (H+t • (1:M)) =
      ginibreCayleyTranslationQ V H+t • (Complex.I • (V.val-1)) := by
  rw [ginibreCayleyTranslationQ_affine V (H+t • (1:M)),ginibreCayleyTranslationQ_affine V H,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,smul_add,smul_comm Complex.I t]
  abel

def ginibreCayleyLineDetPolynomial (V : U) (H : M) : ℂ[X] :=
  ((ginibreCayleyTranslationQ V H).map Polynomial.C+
    (Polynomial.X:ℂ[X]) • ((Complex.I • (V.val-1):M).map Polynomial.C)).det

theorem ginibreCayleyLineDetPolynomial_eval (V : U) (H : M) (t : ℂ) :
    (ginibreCayleyLineDetPolynomial V H).eval t =
      (ginibreCayleyTranslationQ V (H+t • (1:M))).det := by
  unfold ginibreCayleyLineDetPolynomial
  rw [eval_det,matPolyEquiv_eval_eq_map,ginibreCayleyTranslationQ_line]
  congr 1
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

theorem ginibreCayleyLineDetPolynomial_ne_zero (V : U) (H : M) (hH : H.IsHermitian) :
    ginibreCayleyLineDetPolynomial V H ≠ 0 := by
  intro h
  have h' := ginibreCayleyLineDetPolynomial_eval V H Complex.I
  rw [h,Polynomial.eval_zero] at h'
  exact (isUnit_det_ginibreCayleyTranslationQ_imaginaryShift V H hH).ne_zero h'.symm

theorem finite_ginibreCayleyPoles_scalar_line (V : U) (H : M) (hH : H.IsHermitian) :
    Set.Finite {t : ℝ | ¬IsUnit (ginibreCayleyTranslationQ V (H+(t:ℂ) • (1:M))).det} := by
  have h := Polynomial.finite_setOfPred_isRoot (ginibreCayleyLineDetPolynomial_ne_zero V H hH)
  apply (h.preimage Complex.ofReal_injective.injOn).subset
  intro t ht
  change (ginibreCayleyLineDetPolynomial V H).eval (t:ℂ)=0
  rw [ginibreCayleyLineDetPolynomial_eval]
  exact not_ne_iff.mp (fun h' ↦ ht (isUnit_iff_ne_zero.mpr h'))

end NHBandPoisson
