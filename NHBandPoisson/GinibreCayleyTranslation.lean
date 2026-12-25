module

public import NHBandPoisson.GinibreUnitaryCayley

/-! Exact formulas for left translations in the unitary Cayley chart. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

def ginibreCayleyTranslationQ (V : U) (H : M) : M :=
  V.val*ginibreCayleyNumerator H+ginibreCayleyDenominator H

def ginibreCayleyTranslationP (V : U) (H : M) : M :=
  V.val*ginibreCayleyNumerator H-ginibreCayleyDenominator H

def ginibreCayleyTranslation (V : U) (H : M) : M :=
  (-Complex.I) • (ginibreCayleyTranslationP V H*(ginibreCayleyTranslationQ V H)⁻¹)

theorem ginibreCayleyDenominator_conjTranspose (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyDenominator H)ᴴ=ginibreCayleyNumerator H := by
  rw [ginibreCayleyDenominator,ginibreCayleyNumerator,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,hH.eq,Complex.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add]

theorem ginibreCayleyNumerator_conjTranspose (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyNumerator H)ᴴ=ginibreCayleyDenominator H := by
  rw [← ginibreCayleyDenominator_conjTranspose H hH,Matrix.conjTranspose_conjTranspose]

theorem ginibreCayleyTranslation_adjoint_pair (V : U) (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyTranslationQ V H)ᴴ*ginibreCayleyTranslationP V H =
      -((ginibreCayleyTranslationP V H)ᴴ*ginibreCayleyTranslationQ V H) := by
  let D := ginibreCayleyDenominator H
  let N := ginibreCayleyNumerator H
  let W := V.val*N
  have hV : V.valᴴ*V.val=1 := Unitary.star_mul_self_of_mem V.property
  have hPair : Nᴴ*N=Dᴴ*D := by
    have hN : Nᴴ=D := ginibreCayleyNumerator_conjTranspose H hH
    have hD : Dᴴ=N := ginibreCayleyDenominator_conjTranspose H hH
    rw [hN,hD]
    unfold D N ginibreCayleyDenominator ginibreCayleyNumerator
    generalize (Complex.I • H : M) = X
    noncomm_ring
  have hW : Wᴴ*W=Dᴴ*D := by
    unfold W
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Nᴴ*(V.valᴴ*V.val)*N := by noncomm_ring
      _ = _ := by rw [hV,Matrix.mul_one,hPair]
  change (W+D)ᴴ*(W-D)= -((W-D)ᴴ*(W+D))
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub,hW]
  abel

theorem ginibreCayleyTranslation_adjoint_solve (V : U) (H : M) (hH : H.IsHermitian)
    (hQ : IsUnit (ginibreCayleyTranslationQ V H).det) :
    let P := ginibreCayleyTranslationP V H
    let Q := ginibreCayleyTranslationQ V H
    (V.val+1)-(P*Q⁻¹)*(V.val-1) = (4:ℂ) • (Q⁻¹)ᴴ := by
  let P := ginibreCayleyTranslationP V H
  let Q := ginibreCayleyTranslationQ V H
  let D := ginibreCayleyDenominator H
  let N := ginibreCayleyNumerator H
  have hV : V.valᴴ*V.val=1 := Unitary.star_mul_self_of_mem V.property
  have hAdj : Qᴴ*(P*Q⁻¹)=-Pᴴ := by
    rw [← Matrix.mul_assoc,ginibreCayleyTranslation_adjoint_pair V H hH]
    change (-(Pᴴ*Q))*Q⁻¹ = -Pᴴ
    rw [Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv Q hQ,Matrix.mul_one]
  let A := (V.val+1)-(P*Q⁻¹)*(V.val-1)
  have hMul : Qᴴ*A=(4:ℂ) • (1:M) := by
    dsimp only [A]
    rw [Matrix.mul_sub,← Matrix.mul_assoc Qᴴ,hAdj,Matrix.neg_mul,sub_neg_eq_add]
    have hPlus : Qᴴ+Pᴴ=(V.val*N)ᴴ+(V.val*N)ᴴ := by
      change (V.val*N+D)ᴴ+(V.val*N-D)ᴴ=_
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sub]
      abel
    have hMinus : Qᴴ-Pᴴ=Dᴴ+Dᴴ := by
      change (V.val*N+D)ᴴ-(V.val*N-D)ᴴ=_
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sub]
      abel
    calc
      _ = (Qᴴ+Pᴴ)*V.val+(Qᴴ-Pᴴ) := by noncomm_ring
      _ = ((V.val*N)ᴴ+(V.val*N)ᴴ)*V.val+(Dᴴ+Dᴴ) := by rw [hPlus,hMinus]
      _ = Nᴴ+Nᴴ+(Dᴴ+Dᴴ) := by
        rw [Matrix.add_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,hV,Matrix.mul_one]
      _ = _ := by
        have hD : Dᴴ=N := ginibreCayleyDenominator_conjTranspose H hH
        have hN : Nᴴ=D := ginibreCayleyNumerator_conjTranspose H hH
        rw [hD,hN]
        unfold D N ginibreCayleyDenominator ginibreCayleyNumerator
        module
  have hQ' : IsUnit Qᴴ.det := by rw [Matrix.det_conjTranspose]; exact hQ.star
  change A=(4:ℂ) • (Q⁻¹)ᴴ
  calc
    _ = (Qᴴ)⁻¹*(Qᴴ*A) := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hQ',Matrix.one_mul]
    _ = _ := by rw [hMul,Matrix.mul_smul,Matrix.mul_one,Matrix.conjTranspose_nonsing_inv]

theorem ginibreCayleyTranslation_isHermitian (V : U) (H : M) (hH : H.IsHermitian)
    (hQ : IsUnit (ginibreCayleyTranslationQ V H).det) :
    (ginibreCayleyTranslation V H).IsHermitian := by
  let P := ginibreCayleyTranslationP V H
  let Q := ginibreCayleyTranslationQ V H
  have hQ' : IsUnit Qᴴ.det := by rw [Matrix.det_conjTranspose]; exact hQ.star
  have hAdj : (P*Q⁻¹)ᴴ=-(P*Q⁻¹) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv]
    have hEq : Qᴴ*(P*Q⁻¹)=-Pᴴ := by
      rw [← Matrix.mul_assoc,ginibreCayleyTranslation_adjoint_pair V H hH]
      change (-(Pᴴ*Q))*Q⁻¹ = -Pᴴ
      rw [Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv Q hQ,Matrix.mul_one]
    calc
      _ = -((Qᴴ)⁻¹*(-Pᴴ)) := by rw [Matrix.mul_neg,neg_neg]
      _ = _ := by rw [← hEq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hQ',Matrix.one_mul]
  change ((-Complex.I) • (P*Q⁻¹))ᴴ=(-Complex.I) • (P*Q⁻¹)
  rw [Matrix.conjTranspose_smul,hAdj,star_neg,Complex.star_def,Complex.conj_I,neg_neg,smul_neg,neg_smul]

theorem ginibreCayleyTranslation_denominator (V : U) (H : M)
    (hQ : IsUnit (ginibreCayleyTranslationQ V H).det) :
    ginibreCayleyDenominator (ginibreCayleyTranslation V H) =
      (2:ℂ) • (ginibreCayleyDenominator H*(ginibreCayleyTranslationQ V H)⁻¹) := by
  let P := ginibreCayleyTranslationP V H
  let Q := ginibreCayleyTranslationQ V H
  let D := ginibreCayleyDenominator H
  have hI : Complex.I*(-Complex.I)=1 := by rw [mul_neg,Complex.I_mul_I,neg_neg]
  change 1-Complex.I • ((-Complex.I) • (P*Q⁻¹)) = (2:ℂ) • (D*Q⁻¹)
  rw [smul_smul,hI,one_smul,← Matrix.mul_nonsing_inv Q hQ,← Matrix.sub_mul]
  have h : Q-P=(2:ℂ) • D := by
    change (V.val*ginibreCayleyNumerator H+D)-(V.val*ginibreCayleyNumerator H-D)=_
    module
  rw [h,Matrix.smul_mul]

end NHBandPoisson
