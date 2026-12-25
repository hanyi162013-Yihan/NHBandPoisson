module

public import NHBandPoisson.GinibreCentralApproximateIdentity
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! The square root of the chordal energy is a bi-invariant
distance from the identity and is subadditive on products. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem sqrt_ginibreHilbertSchmidtSq_add_le (X Y : M) :
    Real.sqrt (ginibreHilbertSchmidtSq (X+Y))≤
      Real.sqrt (ginibreHilbertSchmidtSq X)+Real.sqrt (ginibreHilbertSchmidtSq Y) := by
  let flatten (Z : M) : PiLp 2 (fun _ : Fin k × Fin k ↦ ℂ) :=
    WithLp.toLp 2 (fun p ↦ Z p.1 p.2)
  have hN (Z : M) : ‖flatten Z‖=Real.sqrt (ginibreHilbertSchmidtSq Z) := by
    rw [PiLp.norm_eq_of_L2,ginibreHilbertSchmidtSq_eq_sum]
    change Real.sqrt (∑ p : Fin k × Fin k, ‖Z p.1 p.2‖^2)=_
    rw [← Finset.univ_product_univ,Finset.sum_product]
  have hAdd : flatten (X+Y)=flatten X+flatten Y := rfl
  rw [← hN,← hN,← hN,hAdd]
  exact norm_add_le _ _

theorem ginibreHilbertSchmidtSq_unitary_mul (u : U) (X : M) :
    ginibreHilbertSchmidtSq (u.val*X)=ginibreHilbertSchmidtSq X := by
  unfold ginibreHilbertSchmidtSq
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc u.valᴴ u.val X,
    complexUnitary_conjTranspose_mul,Matrix.one_mul]

theorem ginibreHilbertSchmidtSq_mul_unitary (X : M) (u : U) :
    ginibreHilbertSchmidtSq (X*u.val)=ginibreHilbertSchmidtSq X := by
  unfold ginibreHilbertSchmidtSq
  rw [Matrix.conjTranspose_mul,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    Matrix.mul_assoc X u.val u.valᴴ,complexUnitary_mul_conjTranspose,Matrix.mul_one,
    Matrix.trace_mul_comm]

def ginibreUnitaryChordalLength (u : U) : ℝ := Real.sqrt (ginibreAngularStepEnergy u)

theorem continuous_ginibreUnitaryChordalLength : Continuous (@ginibreUnitaryChordalLength k) :=
  Real.continuous_sqrt.comp continuous_ginibreAngularStepEnergy

theorem ginibreUnitaryChordalLength_nonneg (u : U) : 0≤ginibreUnitaryChordalLength u :=
  Real.sqrt_nonneg _

theorem ginibreUnitaryChordalLength_inv (u : U) :
    ginibreUnitaryChordalLength u⁻¹=ginibreUnitaryChordalLength u := by
  unfold ginibreUnitaryChordalLength
  rw [ginibreAngularStepEnergy_inv]

theorem ginibreUnitaryChordalLength_mul_le (u v : U) :
    ginibreUnitaryChordalLength (u*v)≤ginibreUnitaryChordalLength u+ginibreUnitaryChordalLength v := by
  have he : u.val*v.val-1=(u.val-1)+u.val*(v.val-1) := by noncomm_ring
  unfold ginibreUnitaryChordalLength ginibreAngularStepEnergy
  change Real.sqrt (ginibreHilbertSchmidtSq (u.val*v.val-1))≤_
  rw [he]
  refine (sqrt_ginibreHilbertSchmidtSq_add_le _ _).trans_eq ?_
  rw [ginibreHilbertSchmidtSq_unitary_mul]

theorem ginibreUnitaryChordalLength_inv_mul (u v : U) :
    ginibreUnitaryChordalLength (u⁻¹*v)=Real.sqrt (ginibreHilbertSchmidtSq (v.val-u.val)) := by
  unfold ginibreUnitaryChordalLength ginibreAngularStepEnergy
  change Real.sqrt (ginibreHilbertSchmidtSq (u.valᴴ*v.val-1))=_
  rw [show u.valᴴ*v.val-1=u.valᴴ*(v.val-u.val) by
    rw [Matrix.mul_sub,complexUnitary_conjTranspose_mul]]
  exact congrArg Real.sqrt (ginibreHilbertSchmidtSq_unitary_mul u⁻¹ (v.val-u.val))

end NHBandPoisson
