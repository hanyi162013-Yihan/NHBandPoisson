module

public import NHBandPoisson.ComplexUnitaryHaar
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing

/-! The Cayley chart on Hermitian matrices and its exact two-point identity. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

def ginibreCayleyDenominator (H : M) : M :=
  1-Complex.I • H

def ginibreCayleyNumerator (H : M) : M :=
  1+Complex.I • H

private theorem ginibreCayley_skew_adjoint (H : M) (hH : H.IsHermitian) :
    (Complex.I • H)ᴴ = -(Complex.I • H) := by
  rw [Matrix.conjTranspose_smul,hH.eq,Complex.star_def,Complex.conj_I,neg_smul]

private theorem ginibreCayley_denominator_adjoint (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyDenominator H)ᴴ = ginibreCayleyNumerator H := by
  simp only [ginibreCayleyDenominator,ginibreCayleyNumerator,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,ginibreCayley_skew_adjoint H hH,sub_neg_eq_add]

private theorem ginibreCayley_numerator_adjoint (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyNumerator H)ᴴ = ginibreCayleyDenominator H := by
  rw [← ginibreCayley_denominator_adjoint H hH,Matrix.conjTranspose_conjTranspose]

private theorem ginibreCayley_factors_commute (H : M) :
    ginibreCayleyDenominator H * ginibreCayleyNumerator H =
      ginibreCayleyNumerator H * ginibreCayleyDenominator H := by
  let B := Complex.I • H
  change (1-B)*(1+B)=(1+B)*(1-B)
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul]
  abel

theorem isUnit_det_ginibreCayleyDenominator (H : M) (hH : H.IsHermitian) :
    IsUnit (ginibreCayleyDenominator H).det := by
  let B := Complex.I • H
  let D := ginibreCayleyDenominator H
  have hGram : Dᴴ*D = 1+Bᴴ*B := by
    rw [ginibreCayley_denominator_adjoint H hH]
    change (1+B)*(1-B) = 1+Bᴴ*B
    have hb : Bᴴ = -B := ginibreCayley_skew_adjoint H hH
    rw [hb]
    simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,Matrix.neg_mul]
    abel
  have h : (Dᴴ*D).PosDef := hGram ▸
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self B))
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  rw [Matrix.det_mul] at hU
  exact isUnit_of_mul_isUnit_right hU

theorem ginibreCayleyMatrix_mem_unitaryGroup (H : M) (hH : H.IsHermitian) :
    ginibreCayleyNumerator H*(ginibreCayleyDenominator H)⁻¹ ∈ Matrix.unitaryGroup F ℂ := by
  let D := ginibreCayleyDenominator H
  let N := ginibreCayleyNumerator H
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (N*D⁻¹)ᴴ*(N*D⁻¹)=1
  have hGram : Nᴴ*N = Dᴴ*D := by
    rw [ginibreCayley_denominator_adjoint H hH,ginibreCayley_numerator_adjoint H hH,
      ginibreCayley_factors_commute H]
  calc
    _ = (D*D⁻¹)ᴴ*(D*D⁻¹) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Nᴴ N,← Matrix.mul_assoc Dᴴ D,hGram]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_det_ginibreCayleyDenominator H hH),
        Matrix.conjTranspose_one,Matrix.one_mul]

/-- The Cayley transform with the positive imaginary direction at the identity. -/
def ginibreCayley (H : M) (hH : H.IsHermitian) : ComplexUnitary F :=
  ⟨ginibreCayleyNumerator H*(ginibreCayleyDenominator H)⁻¹,ginibreCayleyMatrix_mem_unitaryGroup H hH⟩

theorem ginibreCayley_mul_denominator (H : M) (hH : H.IsHermitian) :
    (ginibreCayley H hH).val*ginibreCayleyDenominator H = ginibreCayleyNumerator H := by
  change (ginibreCayleyNumerator H*(ginibreCayleyDenominator H)⁻¹)*ginibreCayleyDenominator H = _
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_det_ginibreCayleyDenominator H hH),Matrix.mul_one]

theorem ginibreCayley_denominator_mul (H : M) (hH : H.IsHermitian) :
    ginibreCayleyDenominator H*(ginibreCayley H hH).val = ginibreCayleyNumerator H := by
  change ginibreCayleyDenominator H*(ginibreCayleyNumerator H*(ginibreCayleyDenominator H)⁻¹) = _
  rw [← Matrix.mul_assoc,ginibreCayley_factors_commute,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_ginibreCayleyDenominator H hH),Matrix.mul_one]

/-- Multiplying by the chart denominators recovers the exact Hermitian difference. -/
theorem ginibreCayley_difference (H K : M) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ginibreCayleyDenominator H*((ginibreCayley H hH).val-(ginibreCayley K hK).val)*
      ginibreCayleyDenominator K = (2*Complex.I:ℂ) • (H-K) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,ginibreCayley_denominator_mul,
    Matrix.mul_assoc (ginibreCayleyDenominator H),ginibreCayley_mul_denominator]
  unfold ginibreCayleyDenominator ginibreCayleyNumerator
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul]
  rw [two_mul,add_smul]
  simp only [smul_sub]
  abel

end NHBandPoisson
