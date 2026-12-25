module

public import NHBandPoisson.GinibreSchurAveraging
public import NHBandPoisson.GinibreUnitaryRepresentationAlgebra
public import Mathlib.Data.Matrix.Basis

/-! Haar convolutions of characters through averaged matrix coefficients. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {G I J : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (μ : Measure G) [IsProbabilityMeasure μ]
  {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
  (hρ : Continuous ρ) (hσ : Continuous σ)

theorem ginibreHaarIntertwinerProjection_entry (A : Matrix I J ℂ) (i : I) (j : J) :
    ginibreHaarIntertwinerProjection μ ρ σ hρ hσ A i j =
      ∫ h, ginibreIntertwinerOrbit ρ σ A h i j ∂μ := by
  let f (h : G) (i : I) (j : J) := ginibreIntertwinerOrbit ρ σ A h i j
  have hf : Integrable f μ := integrable_ginibreIntertwinerOrbit μ ρ σ hρ hσ A
  change (∫ h, f h ∂μ) i j = _
  rw [eval_integral hf.eval i, eval_integral (hf.eval i).eval j]

theorem ginibreHaarIntertwinerProjection_single_entry
    (a i : I) (b j : J) :
    ginibreHaarIntertwinerProjection μ ρ σ hρ hσ (Matrix.single a b 1) i j =
      ∫ h, (ρ h).val i a * star ((σ h).val j b) ∂μ := by
  rw [ginibreHaarIntertwinerProjection_entry]
  apply integral_congr_ae
  filter_upwards [] with h
  rw [ginibreIntertwinerOrbit, Matrix.mul_assoc, Matrix.mul_apply]
  rw [Finset.sum_eq_single a]
  · rw [Matrix.single_mul_apply_same, Matrix.conjTranspose_apply, one_mul]
  · intro x _ hx
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hx, mul_zero]
  · simp

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
include hρ in
theorem continuous_ginibreUnitaryCharacter :
    Continuous (ginibreUnitaryCharacter ρ) := by
  have h : Continuous (fun g : G ↦ (ρ g).val) := continuous_subtype_val.comp hρ
  exact continuous_finsetSum _ fun i _ ↦ h.matrix_elem i i

theorem integral_ginibreUnitaryCharacter_convolution_eq_sum (g : G) :
    (∫ h, ginibreUnitaryCharacter ρ h * ginibreUnitaryCharacter σ (h⁻¹*g) ∂μ) =
      ∑ a : I, ∑ b : J, ∑ c : J,
        ginibreHaarIntertwinerProjection μ ρ σ hρ hσ (Matrix.single a b 1) a c *
          (σ g).val c b := by
  let f (a : I) (b c : J) (h : G) :=
    (ρ h).val a a * star ((σ h).val c b) * (σ g).val c b
  have hR : Continuous (fun g : G ↦ (ρ g).val) := continuous_subtype_val.comp hρ
  have hS : Continuous (fun g : G ↦ (σ g).val) := continuous_subtype_val.comp hσ
  have hf (a : I) (b c : J) : Continuous (f a b c) :=
    ((hR.matrix_elem a a).mul (hS.matrix_elem c b).star).mul continuous_const
  have hIntegrable {f : G → ℂ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun (h : G) :
      ginibreUnitaryCharacter ρ h * ginibreUnitaryCharacter σ (h⁻¹*g) =
        ∑ a, ∑ b, ∑ c, f a b c h := by
    unfold ginibreUnitaryCharacter
    rw [map_mul, map_inv]
    change (ρ h).val.trace * ((σ h).valᴴ*(σ g).val).trace = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, f, mul_assoc]
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun a _ ↦ hIntegrable
    (continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun c _ ↦ hf a b c))]
  congr 1
  funext a
  rw [integral_finsetSum _ (fun b _ ↦ hIntegrable
    (continuous_finsetSum _ fun c _ ↦ hf a b c))]
  congr 1
  funext b
  rw [integral_finsetSum _ (fun c _ ↦ hIntegrable (hf a b c))]
  congr 1
  funext c
  rw [ginibreHaarIntertwinerProjection_single_entry]
  exact integral_mul_const _ _

section Haar

variable [MeasurableMul G] [Measure.IsMulLeftInvariant μ]

include hρ hσ in
theorem integral_ginibreUnitaryCharacter_convolution_eq_zero
    (h : ginibreIntertwinerSpace ρ σ = ⊥) (g : G) :
    (∫ x, ginibreUnitaryCharacter ρ x * ginibreUnitaryCharacter σ (x⁻¹*g) ∂μ) = 0 := by
  rw [integral_ginibreUnitaryCharacter_convolution_eq_sum μ hρ hσ g]
  have hP (A : Matrix I J ℂ) : ginibreHaarIntertwinerProjection μ ρ σ hρ hσ A=0 := by
    have hA := ginibreHaarIntertwinerProjection_mem μ ρ σ hρ hσ A
    rwa [h, Submodule.mem_bot] at hA
  simp [hP]

omit [MeasurableMul G] [Measure.IsMulLeftInvariant μ] in
theorem trace_ginibreHaarIntertwinerProjection_self (A : Matrix I I ℂ) :
    (ginibreHaarIntertwinerProjection μ ρ ρ hρ hρ A).trace = A.trace := by
  let T : (I → I → ℂ) →L[ℂ] ℂ :=
    (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap
  have hT (B : Matrix I I ℂ) : T B = B.trace := rfl
  have hInt := T.integral_comp_comm (integrable_ginibreIntertwinerOrbit μ ρ ρ hρ hρ A)
  change T (∫ h, ginibreIntertwinerOrbit ρ ρ A h ∂μ) = _
  refine hInt.symm.trans ?_
  simp_rw [hT, ginibreIntertwinerOrbit, Matrix.trace_mul_comm (_ * A),
    ← Matrix.mul_assoc, complexUnitary_conjTranspose_mul, Matrix.one_mul]
  simp

theorem ginibreHaarIntertwinerProjection_eq_trace_normalized
    [Nonempty I]
    (hscalar : ∀ T ∈ ginibreIntertwinerSpace ρ ρ, ∃ z : ℂ, T = z • 1)
    (A : Matrix I I ℂ) :
    ginibreHaarIntertwinerProjection μ ρ ρ hρ hρ A =
      (A.trace / (Fintype.card I : ℂ)) • 1 := by
  obtain ⟨z, hz⟩ := hscalar _ (ginibreHaarIntertwinerProjection_mem μ ρ ρ hρ hρ A)
  have htrace := trace_ginibreHaarIntertwinerProjection_self μ hρ A
  rw [hz, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htrace
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hz, ← htrace, mul_div_cancel_right₀ _ hcard]

include hρ in
theorem integral_ginibreUnitaryCharacter_convolution_self
    [Nonempty I]
    (hscalar : ∀ T ∈ ginibreIntertwinerSpace ρ ρ, ∃ z : ℂ, T = z • 1) (g : G) :
    (∫ x, ginibreUnitaryCharacter ρ x * ginibreUnitaryCharacter ρ (x⁻¹*g) ∂μ) =
      ginibreUnitaryCharacter ρ g / (Fintype.card I : ℂ) := by
  rw [integral_ginibreUnitaryCharacter_convolution_eq_sum μ hρ hρ g]
  simp_rw [ginibreHaarIntertwinerProjection_eq_trace_normalized μ hρ hscalar]
  have htrace (a b : I) : (Matrix.single a b (1 : ℂ)).trace = if a=b then 1 else 0 := by
    by_cases h : a=b
    · subst b
      simp [Matrix.trace, Matrix.diag, Matrix.single]
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro i _
      simp only [Matrix.diag, Matrix.single, Matrix.of_apply, ite_eq_right_iff]
      intro hi
      exact (h (hi.1.trans hi.2.symm)).elim
  simp_rw [htrace, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [ginibreUnitaryCharacter, Matrix.trace, Matrix.diag, div_eq_mul_inv, Finset.mul_sum, mul_comm]

end Haar

end NHBandPoisson
