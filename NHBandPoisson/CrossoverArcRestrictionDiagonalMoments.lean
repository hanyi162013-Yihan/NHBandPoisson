module

public import NHBandPoisson.CrossoverArcRestrictionDiagonalCofactor

/-! The one-diagonal Jacobian cancels the two velocity denominators.
On a maximal principal-minor chart the resulting marks are bounded
uniformly on compact spectral windows. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

private theorem norm_sum_div_le_of_max_cofactor (a b : I→ℂ) {i : I} (hi : a i≠0)
    (hMax : ∀ j,‖a j‖≤‖a i‖) : ‖(∑ j,b j*a j)/a i‖≤∑ j,‖b j‖ := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [mul_div_assoc,norm_mul,norm_div]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((div_le_one (norm_pos_iff.mpr hi)).mpr (hMax j))

set_option maxHeartbeats 1600000 in
theorem crossoverArcRestriction_diagonalMoment_marks_le
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ u : ℂ)
    (f : ℂ→ℂ) (i : I) {R : ℝ} (hu : ‖u‖≤R) :
    let Y := crossoverArcRestrictionMatrix U V A H η ε s σ u
    let a (j : I) := (principalMinor Y j).det
    let p' := (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u
    let J := ENNReal.ofReal (‖p'/a i‖^2)
    let B := ∑ j,‖ε*η j‖
    let C := ∑ j,‖ε‖*(‖H j‖+R)*‖crossoverArcRestrictionWeightSlope U V j‖
    p'≠0 → a i≠0 → (∀ j,‖a j‖≤‖a i‖) →
      J*crossoverArcRestrictionRootSquareMark U V A H η ε s σ f u≤ENNReal.ofReal ((B*‖f u‖)^2) ∧
      J*crossoverArcRestrictionRootVelocityMark U V A H η ε s σ f u≤
        ENNReal.ofReal (B*C*‖crossoverWirtingerBar f u‖) := by
  intro Y a p' J B C hp hi hMax
  let Dσ := deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε s t).eval u) σ
  let Ds := deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε t σ).eval u) s
  have hCof := crossoverArcRestrictionPencil_diagonalCofactors U V hVU A H η ε s σ u
  have hσ : ‖Dσ/a i‖≤B := by
    have he : Dσ=∑ j, (ε*η j)*a j := hCof.2.1
    rw [he]
    exact norm_sum_div_le_of_max_cofactor a (fun j ↦ ε*η j) hi hMax
  have hs : ‖Ds/a i‖≤C := calc
    _ ≤ ∑ j,‖ε*(H j-u)*crossoverArcRestrictionWeightSlope U V j‖ := by
      have he : Ds=∑ j,(ε*(H j-u)*crossoverArcRestrictionWeightSlope U V j)*a j := hCof.2.2
      rw [he]
      exact norm_sum_div_le_of_max_cofactor a (fun j ↦ ε*(H j-u)*crossoverArcRestrictionWeightSlope U V j)
        hi hMax
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right hu ‖H j‖)) (norm_nonneg _))
        (norm_nonneg _)
  have h₁ (v : ℂ) : ‖p'/a i‖*‖-v/p'‖=‖v/a i‖ := by
    rw [← norm_mul,show (p'/a i)*(-v/p')=-(v/a i) by field_simp [hp,hi] <;> ring,norm_neg]
  constructor
  · unfold J crossoverArcRestrictionRootSquareMark crossoverArcRestrictionRootWeight
    change ENNReal.ofReal (‖p'/a i‖^2)*ENNReal.ofReal (‖(-Dσ/p')*f u‖^2)≤_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,norm_mul,← mul_assoc,h₁]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)) 2)
  · unfold J crossoverArcRestrictionRootVelocityMark crossoverArcRestrictionRootWeight
      crossoverArcRestrictionInterpolationVelocity
    change ENNReal.ofReal (‖p'/a i‖^2)*
      ENNReal.ofReal ‖(-Dσ/p')*star (-Ds/p')*crossoverWirtingerBar f u‖≤_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),norm_mul,norm_mul,norm_star]
    apply ENNReal.ofReal_le_ofReal
    rw [show ‖p'/a i‖^2*(‖-Dσ/p'‖*‖-Ds/p'‖*‖crossoverWirtingerBar f u‖)=
      (‖p'/a i‖*‖-Dσ/p'‖)*(‖p'/a i‖*‖-Ds/p'‖)*‖crossoverWirtingerBar f u‖ by ring,h₁,h₁]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hσ hs (norm_nonneg _) ((norm_nonneg _).trans hσ))
      (norm_nonneg _)

theorem exists_max_crossoverArcRestriction_diagonalCofactor
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ u : ℂ)
    (hp : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u≠0) :
    let Y := crossoverArcRestrictionMatrix U V A H η ε s σ u
    let a (j : I) := (principalMinor Y j).det
    ∃ i,a i≠0 ∧ ∀ j,‖a j‖≤‖a i‖ := by
  intro Y a
  have hCof := (crossoverArcRestrictionPencil_diagonalCofactors U V hVU A H η ε s σ u).1
  change (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u=
    ∑ i,(-ε*crossoverArcRestrictionWeight U V s i)*a i at hCof
  have hNonzero : ∃ j,a j≠0 := by
    by_contra! hz
    exact hp (by simp [hCof,hz])
  obtain ⟨j,hj⟩ := hNonzero
  obtain ⟨i,-,hMax⟩ := Finset.exists_max_image Finset.univ (fun k ↦ ‖a k‖)
    ⟨j,Finset.mem_univ j⟩
  refine ⟨i,fun hi ↦ hj (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))),fun k ↦ hMax k (Finset.mem_univ _)⟩
  simpa only [hi,norm_zero] using hMax j (Finset.mem_univ _)

end NHBandPoisson
