module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

/-! The residual row covariance after imposing the ordered flag
constraint of §10.2 in arXiv:2612.04018. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def flagConstraintCovariance (Λ : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  Vᴴ * Λ * V

def flagRowResidualCovariance (Λ : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  Λ - Λ * V * (flagConstraintCovariance Λ V)⁻¹ * Vᴴ * Λ

theorem flagRowResidualCovariance_sub_posSemidef
    (Λ : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (hΛ : Λ.PosSemidef) :
    (Λ - flagRowResidualCovariance Λ V).PosSemidef := by
  have hC : (flagConstraintCovariance Λ V).PosSemidef := hΛ.conjTranspose_mul_mul_same V
  have h := hC.inv.conjTranspose_mul_mul_same (Vᴴ * Λ)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hΛ.isHermitian.eq] at h
  unfold flagRowResidualCovariance
  rw [sub_sub_cancel]
  simpa only [Matrix.mul_assoc] using h

theorem flagRowResidualCovariance_posSemidef [DecidableEq ι]
    (Λ : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (hΛ : Λ.PosSemidef)
    (hC : (flagConstraintCovariance Λ V).PosDef) :
    (flagRowResidualCovariance Λ V).PosSemidef := by
  let C := flagConstraintCovariance Λ V
  let F := V * C⁻¹ * Vᴴ * Λ
  have hU : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hCstar : C⁻¹ᴴ = C⁻¹ := hC.isHermitian.inv.eq
  have hAdj : Fᴴ * Λ = Λ * F := by
    simp only [F,conjTranspose_mul,hΛ.isHermitian.eq,hCstar,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hIdem : F * F = F := by
    calc
      _ = V * (C⁻¹ * (Vᴴ * Λ * V)) * C⁻¹ * Vᴴ * Λ := by
        simp only [F,Matrix.mul_assoc]
      _ = F := by
        change V * (C⁻¹*C) * C⁻¹ * Vᴴ * Λ = _
        rw [C.nonsing_inv_mul hU,Matrix.mul_one]
  have hCov : (1-F)ᴴ * Λ * (1-F) = flagRowResidualCovariance Λ V := by
    rw [conjTranspose_sub,conjTranspose_one,sub_mul,Matrix.one_mul,sub_mul,mul_sub,
      Matrix.mul_one,mul_sub,Matrix.mul_one,hAdj,Matrix.mul_assoc,hIdem,sub_self,sub_zero]
    simp only [flagRowResidualCovariance,F,C,Matrix.mul_assoc]
  exact hCov ▸ hΛ.conjTranspose_mul_mul_same (1-F)

theorem flagRowResidualCovariance_mul_frame
    (Λ : Matrix ι ι ℂ) (V : Matrix ι κ ℂ)
    (hC : (flagConstraintCovariance Λ V).PosDef) :
    flagRowResidualCovariance Λ V * V = 0 := by
  let C := flagConstraintCovariance Λ V
  have hU : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  unfold flagRowResidualCovariance
  rw [Matrix.sub_mul]
  have h : Λ * V * (flagConstraintCovariance Λ V)⁻¹ * Vᴴ * Λ * V = (Λ * V) * (C⁻¹ * C) := by
    simp only [C,flagConstraintCovariance,Matrix.mul_assoc]
  rw [h,C.nonsing_inv_mul hU,Matrix.mul_one,sub_self]

def flagComplementCovariance [Fintype η] (Λ : Matrix ι ι ℂ)
    (V : Matrix ι κ ℂ) (U : Matrix ι η ℂ) : Matrix η η ℂ :=
  Uᴴ * flagRowResidualCovariance Λ V * U

theorem flagComplementCovariance_posSemidef [DecidableEq ι] [Fintype η]
    (Λ : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (U : Matrix ι η ℂ)
    (hΛ : Λ.PosSemidef) (hC : (flagConstraintCovariance Λ V).PosDef) :
    (flagComplementCovariance Λ V U).PosSemidef :=
  (flagRowResidualCovariance_posSemidef Λ V hΛ hC).conjTranspose_mul_mul_same U

theorem one_sub_sum_flagComplementCovariance_posSemidef [DecidableEq ι]
    [Fintype η] [DecidableEq η] {J : Type*} [Fintype J]
    (Λ : J → Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (U : Matrix ι η ℂ)
    (hΛ : ∀ i, (Λ i).PosSemidef) (hSum : (∑ i, Λ i) = 1)
    (hU : Uᴴ * U = 1) :
    ((1 : Matrix η η ℂ) - ∑ i, flagComplementCovariance (Λ i) V U).PosSemidef := by
  have hLoss : (∑ i, (Λ i - flagRowResidualCovariance (Λ i) V)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ flagRowResidualCovariance_sub_posSemidef (Λ i) V (hΛ i)
  have h := hLoss.conjTranspose_mul_mul_same U
  rw [Finset.sum_sub_distrib,hSum,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hU,
    Matrix.mul_sum,Matrix.sum_mul] at h
  exact h

end NHBandPoisson
