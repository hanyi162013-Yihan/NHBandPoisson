module

public import NHBandPoisson.ComplexUnitaryHaar
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Averaging a matrix between two unitary representations projects
onto the space of intertwiners. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {G I J : Type*} [Group G]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "M" => Matrix I J ℂ

def ginibreIntertwinerSpace (ρ : G →* ComplexUnitary I) (σ : G →* ComplexUnitary J) :
    Submodule ℂ M where
  carrier := {A | ∀ g, (ρ g).val*A=A*(σ g).val}
  zero_mem' g := by rw [Matrix.mul_zero,Matrix.zero_mul]
  add_mem' {A B} hA hB g := by
    rw [Matrix.mul_add,Matrix.add_mul,hA g,hB g]
  smul_mem' c A hA g := by
    rw [Matrix.mul_smul,Matrix.smul_mul,hA g]

section Haar

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (ρ : G →* ComplexUnitary I) (σ : G →* ComplexUnitary J)

def ginibreIntertwinerOrbit (A : M) (g : G) : M :=
  (ρ g).val*A*(σ g).valᴴ

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
theorem continuous_ginibreIntertwinerOrbit (hρ : Continuous ρ) (hσ : Continuous σ) (A : M) :
    Continuous (ginibreIntertwinerOrbit ρ σ A) := by
  have hR : Continuous (fun g : G ↦ (ρ g).val) := continuous_subtype_val.comp hρ
  have hS : Continuous (fun g : G ↦ (σ g).val) := continuous_subtype_val.comp hσ
  exact (hR.matrix_mul (continuous_const (y:=A))).matrix_mul hS.matrix_conjTranspose

theorem integrable_ginibreIntertwinerOrbit (hρ : Continuous ρ) (hσ : Continuous σ) (A : M) :
    Integrable (ε := I → J → ℂ) (ginibreIntertwinerOrbit ρ σ A) μ := by
  change Integrable (fun g (i : I) (j : J) ↦ ginibreIntertwinerOrbit ρ σ A g i j) μ
  apply integrable_pi_iff.mpr
  intro i
  apply integrable_pi_iff.mpr
  intro j
  have hc := (continuous_ginibreIntertwinerOrbit ρ σ hρ hσ A).matrix_elem i j
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def ginibreHaarIntertwinerProjection (hρ : Continuous ρ) (hσ : Continuous σ) : M →ₗ[ℂ] M where
  toFun A := ∫ g, ginibreIntertwinerOrbit ρ σ A g ∂μ
  map_add' A B := by
    simp_rw [ginibreIntertwinerOrbit,Matrix.mul_add,Matrix.add_mul]
    exact integral_add (integrable_ginibreIntertwinerOrbit μ ρ σ hρ hσ A)
      (integrable_ginibreIntertwinerOrbit μ ρ σ hρ hσ B)
  map_smul' c A := by
    simp_rw [ginibreIntertwinerOrbit,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]
    exact integral_smul c (ginibreIntertwinerOrbit ρ σ A)

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
theorem ginibreIntertwinerOrbit_mul_left (A : M) (g h : G) :
    ginibreIntertwinerOrbit ρ σ A (g*h) =
      (ρ g).val*ginibreIntertwinerOrbit ρ σ A h*(σ g).valᴴ := by
  unfold ginibreIntertwinerOrbit
  rw [map_mul,map_mul]
  change ((ρ g).val*(ρ h).val)*A*((σ g).val*(σ h).val)ᴴ = _
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem ginibreHaarIntertwinerProjection_mem [MeasurableMul G] [Measure.IsMulLeftInvariant μ]
    (hρ : Continuous ρ) (hσ : Continuous σ) (A : M) :
    ginibreHaarIntertwinerProjection μ ρ σ hρ hσ A ∈ ginibreIntertwinerSpace ρ σ := by
  let P := ginibreHaarIntertwinerProjection μ ρ σ hρ hσ A
  change ∀ g, (ρ g).val*P=P*(σ g).val
  intro g
  let L : (I → J → ℂ) →L[ℂ] (I → J → ℂ) := ((mulRightLinearMap I ℂ (σ g).valᴴ).comp
    (mulLeftLinearMap J ℂ (ρ g).val)).toContinuousLinearMap
  have hL (B : M) : L B = (ρ g).val*B*(σ g).valᴴ := rfl
  have hFix : (ρ g).val*P*(σ g).valᴴ=P := by
    rw [← hL]
    change L (∫ h, ginibreIntertwinerOrbit ρ σ A h ∂μ) = _
    have hInt := L.integral_comp_comm (integrable_ginibreIntertwinerOrbit μ ρ σ hρ hσ A)
    have hShift : (∫ h, L (ginibreIntertwinerOrbit ρ σ A h) ∂μ) = P := by
      simp_rw [hL,← ginibreIntertwinerOrbit_mul_left]
      exact integral_mul_left_eq_self _ _
    exact hInt.symm.trans hShift
  have h := congrArg (fun B : M ↦ B*(σ g).val) hFix
  rwa [Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.mul_one] at h

theorem ginibreHaarIntertwinerProjection_eq_of_mem
    (hρ : Continuous ρ) (hσ : Continuous σ) {A : M} (hA : A ∈ ginibreIntertwinerSpace ρ σ) :
    ginibreHaarIntertwinerProjection μ ρ σ hρ hσ A=A := by
  change (∫ g, ginibreIntertwinerOrbit ρ σ A g ∂μ) = _
  change ∀ g, (ρ g).val*A=A*(σ g).val at hA
  have h (g : G) : ginibreIntertwinerOrbit ρ σ A g=A := by
    unfold ginibreIntertwinerOrbit
    rw [hA,Matrix.mul_assoc,complexUnitary_mul_conjTranspose,Matrix.mul_one]
  simp_rw [h,integral_const,probReal_univ,one_smul]

theorem range_ginibreHaarIntertwinerProjection [MeasurableMul G] [Measure.IsMulLeftInvariant μ]
    (hρ : Continuous ρ) (hσ : Continuous σ) :
    (ginibreHaarIntertwinerProjection μ ρ σ hρ hσ).range = ginibreIntertwinerSpace ρ σ := by
  ext A
  constructor
  · rintro ⟨B,rfl⟩
    exact ginibreHaarIntertwinerProjection_mem μ ρ σ hρ hσ B
  · intro hA
    exact ⟨A,ginibreHaarIntertwinerProjection_eq_of_mem μ ρ σ hρ hσ hA⟩

theorem ginibreHaarIntertwinerProjection_idempotent [MeasurableMul G] [Measure.IsMulLeftInvariant μ]
    (hρ : Continuous ρ) (hσ : Continuous σ) :
    ∀ A : M, ginibreHaarIntertwinerProjection μ ρ σ hρ hσ
      (ginibreHaarIntertwinerProjection μ ρ σ hρ hσ A) =
        ginibreHaarIntertwinerProjection μ ρ σ hρ hσ A := fun A ↦
  ginibreHaarIntertwinerProjection_eq_of_mem μ ρ σ hρ hσ
    (ginibreHaarIntertwinerProjection_mem μ ρ σ hρ hσ A)

end Haar

end NHBandPoisson
