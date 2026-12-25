module

public import NHBandPoisson.Scores

/-! Directional differentiation and weighted cancellation of ring scores. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

noncomputable def logMassIncrements {ℓ : ℕ} (x : Fin ℓ → ℝ) : Fin ℓ → ℝ :=
  fun i ↦ x (finRotate ℓ i) - x i

theorem sum_logMassIncrements {ℓ : ℕ} (x : Fin ℓ → ℝ) :
    ∑ i, logMassIncrements x i = 0 := by
  simp only [logMassIncrements, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

private theorem bondResponse_eq_mul_slope (q a b : ℝ) (h : 1 + a + b ≠ 0) :
    bondResponse q a b = a * ratioEnergySlope q (1 + a + b) := by
  unfold bondResponse ratioEnergySlope
  field_simp

private theorem positiveResponse (q u v : ℝ) :
    bondResponse q (Real.exp v) (Real.exp (-u)) =
      Real.exp v * ratioEnergySlope q (neighborhoodRatio u v) := by
  rw [bondResponse_eq_mul_slope q _ _ (by positivity), neighborhoodRatio]
  congr 2
  ring

private theorem negativeResponse (q u v : ℝ) :
    bondResponse q (Real.exp (-u)) (Real.exp v) =
      Real.exp (-u) * ratioEnergySlope q (neighborhoodRatio u v) := by
  rw [bondResponse_eq_mul_slope q _ _ (by positivity)]
  rfl

theorem periodicEnergy_firstDerivative (q : ℝ) {ℓ : ℕ} (x h : Fin ℓ → ℝ) (t : ℝ) :
    HasDerivAt (fun t ↦ periodicEnergy q (fun i ↦ x i + t * h i))
      (∑ i, h i * periodicScore q (fun j ↦ x j + t * h j) i) t := by
  let e := finRotate ℓ
  let y : Fin ℓ → ℝ := fun i ↦ x i + t * h i
  let f (i : Fin ℓ) (t : ℝ) :=
    localEnergy q (x (e.symm i) + t * h (e.symm i)) (x i + t * h i)
  let L (i : Fin ℓ) := bondResponse q (Real.exp (y i)) (Real.exp (-y (e.symm i)))
  let R (i : Fin ℓ) := bondResponse q (Real.exp (-y (e.symm i))) (Real.exp (y i))
  have hd (i : Fin ℓ) : HasDerivAt (f i) (h i * L i - h (e.symm i) * R i) t := by
    have hfirst := hasDerivAt_localEnergy q (x (e.symm i)) (x i) (h (e.symm i)) (h i) t
    convert hfirst using 1
    change h i * L i - h (e.symm i) * R i =
      ratioEnergySlope q (neighborhoodRatio (y (e.symm i)) (y i)) *
        neighborhoodSlope (y (e.symm i)) (y i) (h (e.symm i)) (h i)
    simp only [L, R, positiveResponse, negativeResponse, neighborhoodSlope]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i
  have hreindex :
      ∑ i, h (e.symm i) * R i = ∑ i, h i * R (e i) := by
    simpa only [Equiv.apply_symm_apply] using
      (e.symm.sum_comp (fun i ↦ h i * R (e i)))
  have heq : (∑ i, (h i * L i - h (e.symm i) * R i)) =
      ∑ i, h i * periodicScore q y i := by
    rw [Finset.sum_sub_distrib, hreindex, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : periodicScore q y i = L i - R (e i) := by
      simp only [periodicScore, localScore, L, R, e, Equiv.symm_apply_apply]
    rw [he, mul_sub]
  rw [heq] at hsum
  exact hsum

/-- Positive edge weight used to cancel the cyclic sum of physical scores. -/
noncomputable def scoreWeight {ℓ : ℕ} (x : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ :=
  Real.exp (-(x i + x (finRotate ℓ i)))

theorem scoreWeight_pos {ℓ : ℕ} (x : Fin ℓ → ℝ) (i : Fin ℓ) :
    0 < scoreWeight x i := Real.exp_pos _

theorem sum_weighted_periodicScore {ℓ : ℕ} (q : ℝ) (x : Fin ℓ → ℝ) :
    ∑ i, scoreWeight x i * periodicScore q (logMassIncrements x) i = 0 := by
  let e := finRotate ℓ
  let y := logMassIncrements x
  let B (i : Fin ℓ) := ratioEnergySlope q (neighborhoodRatio (y (e.symm i)) (y i))
  let ψ (i : Fin ℓ) := Real.exp (-(2 * x i)) * B i
  have hid (i : Fin ℓ) : scoreWeight x i * periodicScore q y i = ψ i - ψ (e i) := by
    unfold scoreWeight periodicScore localScore
    change Real.exp (-(x i + x (e i))) *
      (bondResponse q (Real.exp (y i)) (Real.exp (-y (e.symm i))) -
      bondResponse q (Real.exp (-y i)) (Real.exp (y (e i)))) = _
    have h₁ : bondResponse q (Real.exp (y i)) (Real.exp (-y (e.symm i))) =
        Real.exp (y i) * B i := positiveResponse _ _ _
    have h₂ : bondResponse q (Real.exp (-y i)) (Real.exp (y (e i))) =
        Real.exp (-y i) * B (e i) := by
      simpa only [B, Equiv.symm_apply_apply] using negativeResponse q (y i) (y (e i))
    rw [h₁, h₂, mul_sub, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have he₁ : -(x i + x (e i)) + y i = -(2 * x i) := by
      simp only [y, logMassIncrements, e]
      ring
    have he₂ : -(x i + x (e i)) + -y i = -(2 * x (e i)) := by
      simp only [y, logMassIncrements, e]
      ring
    rw [he₁, he₂]
  simp only [← show y = logMassIncrements x from rfl, hid, Finset.sum_sub_distrib,
    Equiv.sum_comp, sub_self]

/-- Centering the gradient by any constant can reduce the sup norm by at most a
factor two, since the original scores have a positive weighted sum of zero. -/
theorem periodicScore_abs_le_twice_centered {ℓ : ℕ} (q : ℝ) (x : Fin ℓ → ℝ)
    {c u : ℝ} (h : ∀ i, |periodicScore q (logMassIncrements x) i - c| ≤ u) :
    ∀ i, |periodicScore q (logMassIncrements x) i| ≤ 2 * u := by
  intro i
  let w := scoreWeight x
  let g := periodicScore q (logMassIncrements x)
  have hw : 0 < ∑ j, w j :=
    Finset.sum_pos (fun j _ ↦ scoreWeight_pos x j) ⟨i, Finset.mem_univ _⟩
  have hsum : ∑ j, w j * g j = 0 := sum_weighted_periodicScore q x
  have hhigh : ∑ j, w j * g j ≤ ∑ j, w j * (c + u) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (h j)).2]) (scoreWeight_pos x j).le
  have hlow : (∑ j, w j * (c - u)) ≤ ∑ j, w j * g j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (h j)).1]) (scoreWeight_pos x j).le
  rw [hsum, ← Finset.sum_mul] at hhigh hlow
  have hc₀ : 0 ≤ c + u := nonneg_of_mul_nonneg_right hhigh hw
  have hc₁ : c - u ≤ 0 := nonpos_of_mul_nonpos_right hlow hw
  change |g i| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h i)).1], by linarith [(abs_le.mp (h i)).2]⟩

end NHBandPoisson
