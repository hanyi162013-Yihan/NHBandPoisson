module

public import NHBandPoisson.CrossoverPhysicalTensorPaths

/-! Joint dependence on the Haar anchor and strict Schur source. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Kronecker Matrix.Norms.L2Operator Topology ComplexOrder MatrixOrder BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J" => Fin (l+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "d" => Fintype.card N
local notation "T" => Matrix (Fin d) (Fin d) ℂ
local notation "Γ" => C(unitInterval,Fin k→Fin k→ℂ)
local notation "State" => (C(unitInterval,Fin k→ℝ)×Γ)
local notation "Q" => EuclideanSpace ℂ P
local notation "Path" => C(unitInterval,Q)
local notation "CP" => C(unitInterval,M)
local notation "CT" => C(unitInterval,T)
local notation "PP" => CrossoverPositiveGramPath k

theorem continuous_crossoverPhysicalTensorWeights_joint :
    Continuous (fun x : (G×(PP×Path))×unitInterval ↦
      crossoverPhysicalTensorWeights x.1.1 x.1.2.1.val x.1.2.2 x.2) := by
  let F₀ (x : (G×(PP×Path))×unitInterval) : M := x.1.2.1.val x.2
  let Y₀ (x : (G×(PP×Path))×unitInterval) : M := x.1.1.val*crossoverCompactAngularMatrix (x.1.2.2 x.2)
  have hF : Continuous F₀ := (continuous_subtype_val.comp continuous_fst.snd.fst).eval continuous_snd
  have hY : Continuous Y₀ := (continuous_subtype_val.comp continuous_fst.fst).matrix_mul
    (continuous_crossoverCompactAngularMatrix.comp (continuous_fst.snd.snd.eval continuous_snd))
  have hInv : Continuous (fun x ↦ (F₀ x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hU := (Matrix.isUnit_iff_isUnit_det _).mp (x.1.2.1.property x.2).isUnit
    apply (continuousAt_matrix_inv (F₀ x) ?_).comp (f:=F₀) hF.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ)=Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hU.ne_zero
  apply Continuous.prodMk
  · apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    exact (hF.matrix_elem i p).mul (hY.matrix_conjTranspose.matrix_elem j q)
  · apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    exact (hInv.matrix_elem i p).mul (hY.matrix_elem j q)

theorem continuous_crossoverPhysicalTensorPaths_joint :
    Continuous (fun x : (G×H)×(ℂ×(PP×Path)) ↦
      crossoverPhysicalTensorPaths x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  let e := (Fintype.equivFin N).symm
  let A := ((G×H)×(ℂ×(PP×Path)))×unitInterval
  have hw := continuous_crossoverPhysicalTensorWeights_joint.comp
    ((continuous_fst.fst.fst.prodMk continuous_fst.snd.snd).prodMk continuous_snd :
      Continuous (fun x : A ↦ ((x.1.1.1,x.1.2.2),x.2)))
  let Z (x : A) : H := x.1.1.2
  let c (x : A) : ℂ := x.1.2.1
  have hZ : Continuous Z := continuous_fst.fst.snd
  have hc : Continuous c := continuous_fst.snd.fst
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_const.matrix_fromBlocks (hc.smul (hZ.matrix_mul hw.snd)).neg
      (hc.smul (hZ.matrix_conjTranspose.matrix_mul hw.fst)).neg continuous_const).matrix_submatrix e e
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hw.fst.matrix_fromBlocks continuous_const continuous_const hw.snd).matrix_submatrix e e

end NHBandPoisson
