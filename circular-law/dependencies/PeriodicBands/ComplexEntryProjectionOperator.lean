module

public import PeriodicBands.ComplexEntryPatternProjection
public import PeriodicBands.OriginalProjectionSmallBall

/-! # The complex-entry projection estimate at an arbitrary fixed operator bound -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def ComplexEntryProjectionConcentration {F : Type*} (laws : F → CenteredUnitLaw) (a c L : ℝ) : Prop :=
  ∀ m n : ℕ, ∀ tags : Fin n → F, ∀ T : Matrix (Fin m) (Fin n) ℂ, ‖T‖ ≤ L → ∀ b : Fin m → ℂ,
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x : Fin n → ℂ | (∑ i, ‖(T *ᵥ x) i + b i‖ ^ 2) ≤ a * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
      3 * Real.exp (-c * ∑ i, ∑ j, ‖T i j‖ ^ 2)

def complexEntryAffineVector {κ ι : Type*} [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℂ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun i => (T *ᵥ x) i + b i)

theorem complex_entry_affine_vector_norm_sq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℂ) :
    ‖complexEntryAffineVector T b x‖ ^ 2 = ∑ i, ‖(T *ᵥ x) i + b i‖ ^ 2 := EuclideanSpace.norm_sq_eq _

theorem complex_entry_affine_energy_smul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℂ) (z : ℂ) :
    (∑ i, ‖((z • T) *ᵥ x) i + (z • b) i‖ ^ 2) =
      ‖z‖ ^ 2 * ∑ i, ‖(T *ᵥ x) i + b i‖ ^ 2 := by
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, norm_mul, mul_pow, Finset.mul_sum]

theorem ComplexEntryProjectionConcentration.scale_operator_bound {F : Type*}
    {laws : F → CenteredUnitLaw} {a c L : ℝ}
    (hSmall : ComplexEntryProjectionConcentration laws a c 1) (hL : 0 < L) :
    ComplexEntryProjectionConcentration laws a (c / L ^ 2) L := by
  intro m n tags T hT b
  let z : ℂ := (L : ℂ)⁻¹
  have hzNorm : ‖z‖ = L⁻¹ := by simp only [z, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hzPos : 0 < ‖z‖ ^ 2 := by rw [hzNorm]; positivity
  have hNorm : ‖z • T‖ ≤ 1 := by
    rw [norm_smul, hzNorm]
    calc
      _ ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 1 := inv_mul_cancel₀ hL.ne'
  have h := hSmall m n tags (z • T) hNorm (z • b)
  have hSet : {x : Fin n → ℂ | (∑ i, ‖((z • T) *ᵥ x) i + (z • b) i‖ ^ 2) ≤
      a * ∑ i, ∑ j, ‖(z • T) i j‖ ^ 2} =
      {x : Fin n → ℂ | (∑ i, ‖(T *ᵥ x) i + b i‖ ^ 2) ≤ a * ∑ i, ∑ j, ‖T i j‖ ^ 2} := by
    ext x
    simp only [Set.mem_setOf_eq, complex_entry_affine_energy_smul, complex_matrix_energy_smul]
    rw [← mul_assoc, mul_comm a (‖z‖ ^ 2), mul_assoc]
    exact mul_le_mul_iff_right₀ hzPos
  rw [hSet, complex_matrix_energy_smul, hzNorm] at h
  convert h using 1
  congr 2
  simp only [inv_pow, div_eq_mul_inv]
  ring

theorem finite_family_centered_complex_projection_operator
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw) {L : ℝ} (hL : 0 < L) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ComplexEntryProjectionConcentration laws a c L := by
  obtain ⟨a, c, ha, hc, hSmall⟩ := finite_family_centered_complex_projection_contraction laws
  exact ⟨a, c / L ^ 2, ha, by positivity, ComplexEntryProjectionConcentration.scale_operator_bound hSmall hL⟩

theorem ComplexEntryProjectionConcentration.norm_small_ball {F : Type*}
    {laws : F → CenteredUnitLaw} {a c L ell : ℝ}
    (hSmall : ComplexEntryProjectionConcentration laws a c L)
    (ha : 0 < a) (hc : 0 < c) (hell : 0 < ell)
    (m n : ℕ) (tags : Fin n → F) (T : Matrix (Fin m) (Fin n) ℂ) (hT : ‖T‖ ≤ L) (b : Fin m → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hMass : ell * r ≤ ∑ i, ∑ j, ‖T i j‖ ^ 2) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x : Fin n → ℂ | ‖complexEntryAffineVector T b x‖ < projectionSmallBallRadius a c ell * Real.sqrt r} ≤
      3 * Real.exp (-projectionSmallBallRadius a c ell * r) := by
  let α := projectionSmallBallRadius a c ell
  have hα : 0 < α := projectionSmallBallRadius_pos ha hc hell
  have hαSq : α ^ 2 ≤ a * ell := by
    have h := (sq_le_sq₀ hα.le (Real.sqrt_nonneg _)).mpr (min_le_left (Real.sqrt (a * ell)) (c * ell))
    simpa only [Real.sq_sqrt (mul_pos ha hell).le] using h
  have hSub : {x : Fin n → ℂ | ‖complexEntryAffineVector T b x‖ < α * Real.sqrt r} ⊆
      {x : Fin n → ℂ | (∑ i, ‖(T *ᵥ x) i + b i‖ ^ 2) ≤ a * ∑ i, ∑ j, ‖T i j‖ ^ 2} := by
    intro x hx
    change (∑ i, ‖(T *ᵥ x) i + b i‖ ^ 2) ≤ a * ∑ i, ∑ j, ‖T i j‖ ^ 2
    have hSquare := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    rw [complex_entry_affine_vector_norm_sq, mul_pow, Real.sq_sqrt hr] at hSquare
    have hRadius := mul_le_mul_of_nonneg_right hαSq hr
    have hMassScaled := mul_le_mul_of_nonneg_left hMass ha.le
    nlinarith
  apply ((measureReal_mono (μ := Measure.pi (fun j => (laws (tags j)).law))
    (h₂ := measure_ne_top _ _) hSub).trans (hSmall m n tags T hT b)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  change -c * (∑ i, ∑ j, ‖T i j‖ ^ 2) ≤ -α * r
  have hαRate : α ≤ c * ell := min_le_right _ _
  have hRate := mul_le_mul_of_nonneg_right hαRate hr
  have hMassScaled := mul_le_mul_of_nonneg_left hMass hc.le
  nlinarith

theorem finite_family_centered_complex_projection_small_ball
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {L ell : ℝ} (hL : 0 < L) (hell : 0 < ell) :
    ∃ a : ℝ, 0 < a ∧ ∀ m n : ℕ, ∀ tags : Fin n → F, ∀ T : Matrix (Fin m) (Fin n) ℂ,
      ‖T‖ ≤ L → ∀ b : Fin m → ℂ, ∀ r : ℝ, 0 ≤ r →
      ell * r ≤ ∑ i, ∑ j, ‖T i j‖ ^ 2 →
      (Measure.pi (fun j => (laws (tags j)).law)).real
        {x : Fin n → ℂ | ‖complexEntryAffineVector T b x‖ < a * Real.sqrt r} ≤ 3 * Real.exp (-a * r) := by
  obtain ⟨a, c, ha, hc, hSmall⟩ := finite_family_centered_complex_projection_operator laws hL
  exact ⟨projectionSmallBallRadius a c ell, projectionSmallBallRadius_pos ha hc hell,
    fun m n tags T hT b r hr hMass => hSmall.norm_small_ball ha hc hell m n tags T hT b hr hMass⟩

end PeriodicBands
