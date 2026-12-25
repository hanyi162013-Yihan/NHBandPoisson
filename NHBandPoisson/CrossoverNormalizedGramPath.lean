module

public import NHBandPoisson.CrossoverPositiveGramAverage
public import Mathlib.Analysis.Matrix.Order

/-! Congruence by the inverse square root of the averaged Gram
preserves positivity and gives a Gram path with unit time average. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Γ[" k "]" => C(unitInterval,Fin k→Fin k→ℂ)

def crossoverNormalizedGramPath (k : ℕ) (μ : Measure unitInterval)
    (P : Γ[k]) : Γ[k] :=
  let b := (CFC.sqrt (crossoverGramAverage k μ P))⁻¹
  ⟨fun t ↦ b*(Matrix.of (P t))*b,(continuous_const.matrix_mul P.continuous).matrix_mul continuous_const⟩

theorem crossoverNormalizedGramPath_posDef (k : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (P : Γ[k]) (hP : ∀ t,Matrix.PosDef (Matrix.of (P t))) (t : unitInterval) :
    Matrix.PosDef (crossoverNormalizedGramPath k μ P t : M[k]) := by
  let A := crossoverGramAverage k μ P
  let S := CFC.sqrt A
  let b := S⁻¹
  have hA : A.PosDef := crossoverGramAverage_posDef k μ P hP
  have hSq : S*S=A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS : IsUnit S := isUnit_of_mul_isUnit_left (hSq ▸ hA.isUnit)
  have hb : IsUnit b := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hS).inv
  have hHerm : S.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A))
  have hBb : bᴴ=b := hHerm.inv
  change (b*(Matrix.of (P t))*b).PosDef
  have h := (hP t).conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hb)
  rw [hBb] at h
  exact h

theorem crossoverGramAverage_mul_left (k : ℕ) (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (B : M[k]) (P : Γ[k]) :
    crossoverGramAverage k μ ⟨fun t ↦ B*(Matrix.of (P t)),continuous_const.matrix_mul P.continuous⟩=
      B*crossoverGramAverage k μ P := by
  ext i j
  let f (r : Fin k) (t : unitInterval) := B i r*P t r j
  have hf (r : Fin k) : Continuous (f r) :=
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply r).comp P.continuous))
  have hI (r : Fin k) : Integrable (f r) μ := (hf r).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ t,∑ r,f r t ∂μ)=∑ r,B i r*(∫ t,P t r j ∂μ)
  rw [integral_finsetSum _ fun r _ ↦ hI r]
  exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _

theorem crossoverGramAverage_mul_right (k : ℕ) (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (P : Γ[k]) (B : M[k]) :
    crossoverGramAverage k μ ⟨fun t ↦ (Matrix.of (P t))*B,P.continuous.matrix_mul continuous_const⟩=
      crossoverGramAverage k μ P*B := by
  ext i j
  let f (r : Fin k) (t : unitInterval) := P t i r*B r j
  have hf (r : Fin k) : Continuous (f r) :=
    ((continuous_apply r).comp ((continuous_apply i).comp P.continuous)).mul continuous_const
  have hI (r : Fin k) : Integrable (f r) μ := (hf r).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ t,∑ r,f r t ∂μ)=∑ r,(∫ t,P t i r ∂μ)*B r j
  rw [integral_finsetSum _ fun r _ ↦ hI r]
  exact Finset.sum_congr rfl fun r _ ↦ integral_mul_const _ _

theorem crossoverGramAverage_normalized_eq_one (k : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (P : Γ[k]) (hP : ∀ t,Matrix.PosDef (Matrix.of (P t))) :
    crossoverGramAverage k μ (crossoverNormalizedGramPath k μ P)=(1:M[k]) := by
  let A := crossoverGramAverage k μ P
  let S := CFC.sqrt A
  let b := S⁻¹
  let Q : Γ[k] := ⟨fun t ↦ b*(Matrix.of (P t)),continuous_const.matrix_mul P.continuous⟩
  have hA : A.PosDef := crossoverGramAverage_posDef k μ P hP
  have hSq : S*S=A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS : IsUnit S := isUnit_of_mul_isUnit_left (hSq ▸ hA.isUnit)
  have hDet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  change crossoverGramAverage k μ ⟨fun t ↦ (Matrix.of (Q t))*b,Q.continuous.matrix_mul continuous_const⟩=_
  rw [crossoverGramAverage_mul_right,show crossoverGramAverage k μ Q=b*A from crossoverGramAverage_mul_left k μ b P]
  rw [← hSq,← Matrix.mul_assoc,show b*S=1 from Matrix.nonsing_inv_mul _ hDet,Matrix.one_mul,
    show S*b=1 from Matrix.mul_nonsing_inv _ hDet]

end NHBandPoisson
