module

public import NHBandPoisson.GammaEntropyMoment

/-! Normalized Gaussian block masses have an exact fourth central
moment, which controls the quadratic entropy normalization error. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem integral_gammaNatShape_pow_succ (n k : ℕ) :
    (∫ x : ℝ, x ^ (k + 1) ∂gammaMeasure (n + 1) 1) =
      ((n : ℝ) + (k : ℝ) + 1) * ∫ x : ℝ, x ^ k ∂gammaMeasure (n + 1) 1 := by
  rw [integral_gammaNatShape_pow, integral_gammaNatShape_pow, ← Nat.add_assoc, Nat.factorial_succ]
  push_cast
  ring

theorem integral_gammaNatShape_sq (n : ℕ) :
    let w := ((n + 1 : ℕ) : ℝ)
    (∫ x : ℝ, x ^ 2 ∂gammaMeasure (n + 1) 1) = w * (w + 1) := by
  intro w
  have h := integral_gammaNatShape_pow_succ n 1
  simp only [pow_one, Nat.cast_one, integral_gammaNatShape_id] at h
  rw [h]
  simp [w, mul_comm, add_assoc]

theorem integral_gammaNatShape_cube (n : ℕ) :
    let w := ((n + 1 : ℕ) : ℝ)
    (∫ x : ℝ, x ^ 3 ∂gammaMeasure (n + 1) 1) = w * (w + 1) * (w + 2) := by
  intro w
  have h := integral_gammaNatShape_pow_succ n 2
  rw [integral_gammaNatShape_sq] at h
  rw [h]
  dsimp [w]
  push_cast
  ring

theorem integral_gammaNatShape_four (n : ℕ) :
    let w := ((n + 1 : ℕ) : ℝ)
    (∫ x : ℝ, x ^ 4 ∂gammaMeasure (n + 1) 1) = w * (w + 1) * (w + 2) * (w + 3) := by
  intro w
  have h := integral_gammaNatShape_pow_succ n 3
  rw [integral_gammaNatShape_cube] at h
  rw [h]
  dsimp [w]
  push_cast
  ring

theorem integrable_gammaNatShape_centered_four (n : ℕ) :
    let w := ((n + 1 : ℕ) : ℝ)
    Integrable (fun x : ℝ ↦ (x - w) ^ 4) (gammaMeasure (n + 1) 1) := by
  intro w
  let : IsProbabilityMeasure (gammaMeasure (n + 1) 1) := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hp (x : ℝ) : (x - w) ^ 4 = x ^ 4 - 4 * w * x ^ 3 + 6 * w ^ 2 * x ^ 2 - 4 * w ^ 3 * x + w ^ 4 := by ring
  simp_rw [hp]
  have h₁ : Integrable (fun x : ℝ ↦ x) (gammaMeasure (n + 1) 1) := by
    simpa only [pow_one] using integrable_gammaNatShape_pow n 1
  exact ((((integrable_gammaNatShape_pow n 4).sub ((integrable_gammaNatShape_pow n 3).const_mul _)).add
    ((integrable_gammaNatShape_pow n 2).const_mul _)).sub (h₁.const_mul _)).add (integrable_const _)

theorem integral_gammaNatShape_centered_four (n : ℕ) :
    let w := ((n + 1 : ℕ) : ℝ)
    (∫ x : ℝ, (x - w) ^ 4 ∂gammaMeasure (n + 1) 1) = 3 * w ^ 2 + 6 * w := by
  intro w
  let ν := gammaMeasure (n + 1) 1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hp (x : ℝ) : (x - w) ^ 4 = x ^ 4 - 4 * w * x ^ 3 + 6 * w ^ 2 * x ^ 2 - 4 * w ^ 3 * x + w ^ 4 := by ring
  have h₁ : Integrable (fun x : ℝ ↦ x) ν := by simpa only [pow_one] using integrable_gammaNatShape_pow n 1
  have hq₁ := h₁.const_mul (4 * w ^ 3)
  have hq₂ := (integrable_gammaNatShape_pow n 2).const_mul (6 * w ^ 2)
  have hq₃ := (integrable_gammaNatShape_pow n 3).const_mul (4 * w)
  have hA := (integrable_gammaNatShape_pow n 4).sub hq₃
  have hB := hA.add hq₂
  have e₁ := integral_sub (integrable_gammaNatShape_pow n 4) hq₃
  have e₂ := integral_add hA hq₂
  have e₃ := integral_sub hB hq₁
  have e₄ := integral_add (hB.sub hq₁) (integrable_const (μ := ν) (w ^ 4))
  simp only [Pi.add_apply, Pi.sub_apply] at e₁ e₂ e₃ e₄
  change (∫ x : ℝ, (x - w) ^ 4 ∂ν) = _
  simp_rw [hp]
  rw [e₄, e₃, e₂, e₁, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  change (∫ x : ℝ, x ^ 4 ∂gammaMeasure (n + 1) 1) -
    4 * w * (∫ x : ℝ, x ^ 3 ∂gammaMeasure (n + 1) 1) +
    6 * w ^ 2 * (∫ x : ℝ, x ^ 2 ∂gammaMeasure (n + 1) 1) -
    4 * w ^ 3 * (∫ x : ℝ, x ∂gammaMeasure (n + 1) 1) + w ^ 4 = _
  rw [integral_gammaNatShape_four, integral_gammaNatShape_cube, integral_gammaNatShape_sq, integral_gammaNatShape_id]
  change w * (w + 1) * (w + 2) * (w + 3) - 4 * w * (w * (w + 1) * (w + 2)) +
    6 * w ^ 2 * (w * (w + 1)) - 4 * w ^ 3 * w + w ^ 4 = _
  ring

end NHBandPoisson
