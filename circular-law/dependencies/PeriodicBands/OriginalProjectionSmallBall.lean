module

public import PeriodicBands.ProjectionOperatorScaling

/-! # Equation (C.15) for finite families of original centered unit-variance laws

The conclusion uses the actual Euclidean norm of the complex image, with
uniform constants over dimensions, prescribed law patterns, maps and shifts.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

def complexAffineVector {κ ι : Type*} [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℝ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun i => (T *ᵥ (fun j => (x j : ℂ))) i + b i)

theorem complexAffineVector_norm_sq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℝ) :
    ‖complexAffineVector T b x‖ ^ 2 = ∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

def projectionSmallBallRadius (a c ell : ℝ) : ℝ := min (Real.sqrt (a * ell)) (c * ell)

theorem projectionSmallBallRadius_pos {a c ell : ℝ} (ha : 0 < a) (hc : 0 < c) (hell : 0 < ell) :
    0 < projectionSmallBallRadius a c ell := lt_min (Real.sqrt_pos.mpr (mul_pos ha hell)) (mul_pos hc hell)

theorem ComplexProjectionConcentration.norm_smallBall {F : Type*} {laws : F → RealEntryLaw}
    {a c L ell : ℝ} (hSmall : ComplexProjectionConcentration laws a c L)
    (ha : 0 < a) (hc : 0 < c) (hell : 0 < ell)
    (m n : ℕ) (tags : Fin n → F) (T : Matrix (Fin m) (Fin n) ℂ) (hT : ‖T‖ ≤ L) (b : Fin m → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hMass : ell * r ≤ ∑ i, ∑ j, ‖T i j‖ ^ 2) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x : Fin n → ℝ | ‖complexAffineVector T b x‖ < projectionSmallBallRadius a c ell * Real.sqrt r} ≤
      3 * Real.exp (-projectionSmallBallRadius a c ell * r) := by
  let α := projectionSmallBallRadius a c ell
  have hα : 0 < α := projectionSmallBallRadius_pos ha hc hell
  have hαRoot : α ≤ Real.sqrt (a * ell) := min_le_left _ _
  have hαRate : α ≤ c * ell := min_le_right _ _
  have hαSq : α ^ 2 ≤ a * ell := by
    have h := (sq_le_sq₀ hα.le (Real.sqrt_nonneg _)).mpr hαRoot
    simpa only [Real.sq_sqrt (mul_pos ha hell).le] using h
  have hSub : {x : Fin n → ℝ | ‖complexAffineVector T b x‖ < α * Real.sqrt r} ⊆
      {x : Fin n → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
        a * ∑ i, ∑ j, ‖T i j‖ ^ 2} := by
    intro x hx
    change ‖complexAffineVector T b x‖ < α * Real.sqrt r at hx
    change (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤ _
    have hSquare := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    rw [complexAffineVector_norm_sq, mul_pow, Real.sq_sqrt hr] at hSquare
    have hRadius := mul_le_mul_of_nonneg_right hαSq hr
    have hMassScaled := mul_le_mul_of_nonneg_left hMass ha.le
    nlinarith
  apply ((measureReal_mono (μ := Measure.pi (fun j => (laws (tags j)).law))
    (h₂ := measure_ne_top _ _) hSub).trans (hSmall m n tags T hT b)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hRate := mul_le_mul_of_nonneg_right hαRate hr
  have hMassScaled := mul_le_mul_of_nonneg_left hMass hc.le
  nlinarith

theorem finite_family_original_projection_smallBall {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {L ell : ℝ} (hL : 0 < L) (hell : 0 < ell) :
    ∃ a : ℝ, 0 < a ∧ ∀ m n : ℕ, ∀ tags : Fin n → F, ∀ T : Matrix (Fin m) (Fin n) ℂ,
      ‖T‖ ≤ L → ∀ b : Fin m → ℂ, ∀ r : ℝ, 0 ≤ r →
      ell * r ≤ ∑ i, ∑ j, ‖T i j‖ ^ 2 →
      (Measure.pi (fun j => (laws (tags j)).law)).real
        {x : Fin n → ℝ | ‖complexAffineVector T b x‖ < a * Real.sqrt r} ≤ 3 * Real.exp (-a * r) := by
  obtain ⟨a, c, ha, hc, hSmall⟩ := finite_family_complex_projection_operator_bound laws hL
  exact ⟨projectionSmallBallRadius a c ell, projectionSmallBallRadius_pos ha hc hell,
    fun m n tags T hT b r hr hMass => hSmall.norm_smallBall ha hc hell m n tags T hT b hr hMass⟩

end PeriodicBands
