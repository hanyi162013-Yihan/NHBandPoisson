module

public import PeriodicBands.FiniteFamilyProjectionSmallBall

/-! # Scaling original-law projection estimates to arbitrary fixed operator bounds -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

def ComplexProjectionConcentration {F : Type*} (laws : F → RealEntryLaw) (a c L : ℝ) : Prop :=
  ∀ m n : ℕ, ∀ tags : Fin n → F, ∀ T : Matrix (Fin m) (Fin n) ℂ, ‖T‖ ≤ L → ∀ b : Fin m → ℂ,
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x : Fin n → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤ a * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
      3 * Real.exp (-c * ∑ i, ∑ j, ‖T i j‖ ^ 2)

theorem complex_matrix_energy_smul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (z : ℂ) :
    (∑ i, ∑ j, ‖(z • T) i j‖ ^ 2) = ‖z‖ ^ 2 * ∑ i, ∑ j, ‖T i j‖ ^ 2 := by
  simp only [Matrix.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

theorem complex_affine_energy_smul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℝ) (z : ℂ) :
    (∑ i, ‖((z • T) *ᵥ (fun j => (x j : ℂ))) i + (z • b) i‖ ^ 2) =
      ‖z‖ ^ 2 * ∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2 := by
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, norm_mul, mul_pow, Finset.mul_sum]

theorem ComplexProjectionConcentration.scale_operator_bound {F : Type*}
    {laws : F → RealEntryLaw} {a c L : ℝ} (hSmall : ComplexProjectionConcentration laws a c 1)
    (hL : 0 < L) : ComplexProjectionConcentration laws a (c / L ^ 2) L := by
  intro m n tags T hT b
  let z : ℂ := (L : ℂ)⁻¹
  have hzNorm : ‖z‖ = L⁻¹ := by
    simp only [z, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hzPos : 0 < ‖z‖ ^ 2 := by rw [hzNorm]; positivity
  have hNorm : ‖z • T‖ ≤ 1 := by
    rw [norm_smul, hzNorm]
    calc
      _ ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 1 := inv_mul_cancel₀ hL.ne'
  have h := hSmall m n tags (z • T) hNorm (z • b)
  have hSet : {x : Fin n → ℝ | (∑ i, ‖((z • T) *ᵥ (fun j => (x j : ℂ))) i + (z • b) i‖ ^ 2) ≤
      a * ∑ i, ∑ j, ‖(z • T) i j‖ ^ 2} =
      {x : Fin n → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
        a * ∑ i, ∑ j, ‖T i j‖ ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, complex_affine_energy_smul, complex_matrix_energy_smul]
    rw [← mul_assoc, mul_comm a (‖z‖ ^ 2), mul_assoc]
    exact mul_le_mul_iff_right₀ hzPos
  rw [hSet, complex_matrix_energy_smul, hzNorm] at h
  convert h using 1
  congr 2
  simp only [inv_pow, div_eq_mul_inv]
  ring

theorem finite_family_complex_projection_operator_bound {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {L : ℝ} (hL : 0 < L) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ComplexProjectionConcentration laws a c L := by
  obtain ⟨a, c, ha, hc, hSmall⟩ := finite_family_complex_projection_contraction laws
  refine ⟨a, c / L ^ 2, ha, by positivity, ?_⟩
  exact ComplexProjectionConcentration.scale_operator_bound hSmall hL

end PeriodicBands
