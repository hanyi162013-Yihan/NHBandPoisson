module

public import NHBandPoisson.GinibreCentralApproximateIdentity
public import NHBandPoisson.GinibreMatrixExponentialTaylor

/-! Entrywise conjugation is a Haar-preserving automorphism of the
complex unitary group and preserves the angular energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

def ginibreMatrixEntryConj (k : ℕ) : Matrix (Fin k) (Fin k) ℂ →+* Matrix (Fin k) (Fin k) ℂ :=
  (starRingEnd ℂ).mapMatrix

@[simp] theorem ginibreMatrixEntryConj_apply (X : M) (i j : Fin k) :
    ginibreMatrixEntryConj k X i j=star (X i j) := rfl

theorem continuous_ginibreMatrixEntryConj : Continuous (ginibreMatrixEntryConj k) := by
  refine continuous_matrix (fun i j ↦ ?_)
  exact Complex.continuous_conj.comp
    ((continuous_apply j).comp (show Continuous (fun A : M ↦ A i) from continuous_apply i))

@[simp] theorem ginibreMatrixEntryConj_involutive (X : M) :
    ginibreMatrixEntryConj k (ginibreMatrixEntryConj k X)=X := by ext; simp

theorem ginibreMatrixEntryConj_conjTranspose (X : M) :
    ginibreMatrixEntryConj k Xᴴ=(ginibreMatrixEntryConj k X)ᴴ :=
  Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ ↦ rfl)

theorem ginibreMatrixEntryConj_mem_unitary (u : U) :
    ginibreMatrixEntryConj k u.val∈unitary M := by
  refine ⟨?_,?_⟩
  · rw [star_eq_conjTranspose,← ginibreMatrixEntryConj_conjTranspose,← map_mul,
      complexUnitary_conjTranspose_mul,map_one]
  · rw [star_eq_conjTranspose,← ginibreMatrixEntryConj_conjTranspose,← map_mul,
      complexUnitary_mul_conjTranspose,map_one]

def ginibreUnitaryEntryConj (k : ℕ) : ComplexUnitary (Fin k) ≃* ComplexUnitary (Fin k) where
  toFun u := ⟨ginibreMatrixEntryConj k u.val,ginibreMatrixEntryConj_mem_unitary u⟩
  invFun u := ⟨ginibreMatrixEntryConj k u.val,ginibreMatrixEntryConj_mem_unitary u⟩
  left_inv u := Subtype.ext (ginibreMatrixEntryConj_involutive u.val)
  right_inv u := Subtype.ext (ginibreMatrixEntryConj_involutive u.val)
  map_mul' u v := Subtype.ext (map_mul (ginibreMatrixEntryConj k) u.val v.val)

theorem continuous_ginibreUnitaryEntryConj : Continuous (ginibreUnitaryEntryConj k) :=
  (continuous_ginibreMatrixEntryConj.comp continuous_subtype_val).subtype_mk _

theorem measurePreserving_ginibreUnitaryEntryConj :
    MeasurePreserving (ginibreUnitaryEntryConj k) (complexUnitaryHaar (Fin k))
      (complexUnitaryHaar (Fin k)) := by
  let : (complexUnitaryHaar (Fin k)).IsHaarMeasure := by
    rw [complexUnitaryHaar_eq_haarMeasure]
    infer_instance
  exact (ginibreUnitaryEntryConj k).toMonoidHom.measurePreserving
    continuous_ginibreUnitaryEntryConj (ginibreUnitaryEntryConj k).surjective (by simp)

theorem ginibreMatrixEntryConj_exp (X : M) :
    ginibreMatrixEntryConj k (ginibreMatrixExponential X)=
      ginibreMatrixExponential (ginibreMatrixEntryConj k X) :=
  NormedSpace.map_exp _ continuous_ginibreMatrixEntryConj X

theorem norm_ginibreMatrixEntryConj (X : M) : ‖ginibreMatrixEntryConj k X‖=‖X‖ := by
  simp only [Matrix.linfty_opNorm_def,ginibreMatrixEntryConj_apply,nnnorm_star]

theorem ginibreAngularStepEnergy_entryConj (u : U) :
    ginibreAngularStepEnergy (ginibreUnitaryEntryConj k u)=ginibreAngularStepEnergy u := by
  unfold ginibreAngularStepEnergy
  change ginibreHilbertSchmidtSq (ginibreMatrixEntryConj k u.val-1)=ginibreHilbertSchmidtSq (u.val-1)
  rw [show ginibreMatrixEntryConj k u.val-1=ginibreMatrixEntryConj k (u.val-1) by
    rw [map_sub,map_one]]
  simp only [ginibreHilbertSchmidtSq_eq_sum,ginibreMatrixEntryConj_apply,norm_star]

end NHBandPoisson
