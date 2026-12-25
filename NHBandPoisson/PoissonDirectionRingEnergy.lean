module

public import NHBandPoisson.GibbsScoreTail

/-! Periodic scores with a separate energy coefficient at every vertex.
This extension is used for a deleted row after conditioning on its missing
share. The weighted cancellation remains exact for unequal coefficients. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


def periodicEnergy (q x : Fin ℓ → ℝ) : ℝ :=
  ∑ i, localEnergy (q i) (x ((finRotate ℓ).symm i)) (x i)

def periodicEnergyCurvature (q x h : Fin ℓ → ℝ) : ℝ :=
  ∑ i, localEnergyCurvature (q i) (x ((finRotate ℓ).symm i)) (x i)
    (h ((finRotate ℓ).symm i)) (h i)

def periodicScore (q y : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ :=
  bondResponse (q i) (Real.exp (y i)) (Real.exp (-y ((finRotate ℓ).symm i))) -
  bondResponse (q (finRotate ℓ i)) (Real.exp (-y i)) (Real.exp (y (finRotate ℓ i)))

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

theorem periodicEnergy_firstDerivative (q : Fin ℓ → ℝ) (x h : Fin ℓ → ℝ) (t : ℝ) :
    HasDerivAt (fun t ↦ periodicEnergy q (fun i ↦ x i + t * h i))
      (∑ i, h i * periodicScore q (fun j ↦ x j + t * h j) i) t := by
  let e := finRotate ℓ
  let y : Fin ℓ → ℝ := fun i ↦ x i + t * h i
  let f (i : Fin ℓ) (t : ℝ) :=
    localEnergy (q i) (x (e.symm i) + t * h (e.symm i)) (x i + t * h i)
  let L (i : Fin ℓ) := bondResponse (q i) (Real.exp (y i)) (Real.exp (-y (e.symm i)))
  let R (i : Fin ℓ) := bondResponse (q i) (Real.exp (-y (e.symm i))) (Real.exp (y i))
  have hd (i : Fin ℓ) : HasDerivAt (f i) (h i * L i - h (e.symm i) * R i) t := by
    have hfirst := hasDerivAt_localEnergy (q i) (x (e.symm i)) (x i) (h (e.symm i)) (h i) t
    convert hfirst using 1
    change h i * L i - h (e.symm i) * R i =
      ratioEnergySlope (q i) (neighborhoodRatio (y (e.symm i)) (y i)) *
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
      simp only [periodicScore, L, R, e, Equiv.symm_apply_apply]
    rw [he, mul_sub]
  rw [heq] at hsum
  exact hsum

theorem sum_weighted_periodicScore (q : Fin ℓ → ℝ) (x : Fin ℓ → ℝ) :
    ∑ i, scoreWeight x i * periodicScore q (logMassIncrements x) i = 0 := by
  let e := finRotate ℓ
  let y := logMassIncrements x
  let B (i : Fin ℓ) := ratioEnergySlope (q i) (neighborhoodRatio (y (e.symm i)) (y i))
  let ψ (i : Fin ℓ) := Real.exp (-(2 * x i)) * B i
  have hid (i : Fin ℓ) : scoreWeight x i * periodicScore q y i = ψ i - ψ (e i) := by
    unfold scoreWeight periodicScore
    change Real.exp (-(x i + x (e i))) *
      (bondResponse (q i) (Real.exp (y i)) (Real.exp (-y (e.symm i))) -
      bondResponse (q (e i)) (Real.exp (-y i)) (Real.exp (y (e i)))) = _
    have h₁ : bondResponse (q i) (Real.exp (y i)) (Real.exp (-y (e.symm i))) =
        Real.exp (y i) * B i := positiveResponse _ _ _
    have h₂ : bondResponse (q (e i)) (Real.exp (-y i)) (Real.exp (y (e i))) =
        Real.exp (-y i) * B (e i) := by
      simpa only [B, Equiv.symm_apply_apply] using negativeResponse (q (e i)) (y i) (y (e i))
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
theorem periodicScore_abs_le_twice_centered (q : Fin ℓ → ℝ) (x : Fin ℓ → ℝ)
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

private theorem localEnergyCurvature_abs_le {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (x y u v : ℝ) :
    |localEnergyCurvature s x y u v|≤7*(u^2+v^2) :=
  ratioEnergyDirectionalCurvature_abs_le hs₀ hs₁ (Real.exp_nonneg (-x)) (Real.exp_nonneg y) u v

/-- The directional second derivative is globally bounded by the squared
Euclidean norm of the direction, uniformly in the ring length. -/
theorem periodicEnergyCurvature_abs_le {s : Fin ℓ → ℝ} (hs₀ : ∀ i,0 ≤ s i) (hs₁ : ∀ i,s i ≤ 1)
    (x h : Fin ℓ → ℝ) :
    |periodicEnergyCurvature s x h| ≤ 14 * (∑ i, h i ^ 2) := by
  let e := (finRotate ℓ).symm
  let f (i : Fin ℓ) := localEnergyCurvature (s i) (x (e i)) (x i) (h (e i)) (h i)
  change |∑ i, f i| ≤ _
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 7 * (h (e i) ^ 2 + h i ^ 2) := Finset.sum_le_sum fun i _ ↦
      localEnergyCurvature_abs_le (hs₀ i) (hs₁ i) _ _ _ _
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp e (fun i ↦ h i ^ 2)]
      ring

theorem hasDerivAt_deriv_periodicEnergy (s : Fin ℓ → ℝ) (x h : Fin ℓ → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun t ↦ periodicEnergy s (fun i ↦ x i + t * h i)))
      (periodicEnergyCurvature s (fun i ↦ x i + t * h i) h) t := by
  let e := (finRotate ℓ).symm
  let f (i : Fin ℓ) (t : ℝ) := localEnergy (s i) (x (e i) + t * h (e i)) (x i + t * h i)
  have hfirst : deriv (fun t ↦ periodicEnergy s (fun i ↦ x i + t * h i)) =
      fun t ↦ ∑ i, deriv (f i) t := by
    funext w
    have hd (i : Fin ℓ) : HasDerivAt (f i) (deriv (f i) w) w :=
      (hasDerivAt_localEnergy (s i) (x (e i)) (x i) (h (e i)) (h i) w).differentiableAt.hasDerivAt
    exact (HasDerivAt.fun_sum fun i _ ↦ hd i).deriv
  rw [hfirst]
  exact HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_deriv_localEnergy (s i) (x (e i)) (x i) (h (e i)) (h i) t

theorem periodicEnergy_taylor_upper {q : Fin ℓ → ℝ} (hq₀ : ∀ i,0 ≤ q i) (hq₁ : ∀ i,q i ≤ 1)
    (y h : Fin ℓ → ℝ) :
    periodicEnergy q (fun i ↦ y i + h i) ≤
      periodicEnergy q y + (∑ i, h i * periodicScore q y i) + 7 * (∑ i, h i ^ 2) := by
  let f (t : ℝ) := periodicEnergy q (fun i ↦ y i + t * h i)
  let d (t : ℝ) := ∑ i, h i * periodicScore q (fun j ↦ y j + t * h j) i
  let dd (t : ℝ) := periodicEnergyCurvature q (fun i ↦ y i + t * h i) h
  have hf (t : ℝ) : HasDerivAt f (d t) t := periodicEnergy_firstDerivative q y h t
  have hderiv : deriv f = d := funext fun t ↦ (hf t).deriv
  have hd (t : ℝ) : HasDerivAt d (dd t) t :=
    hderiv ▸ hasDerivAt_deriv_periodicEnergy q y h t
  have hh := quadratic_upper_of_second_derivative hf hd
    (C := 14 * ∑ i, h i ^ 2) fun t _ ↦
      (le_abs_self _).trans (periodicEnergyCurvature_abs_le hq₀ hq₁ _ _)
  simp only [f, d, zero_mul, add_zero, one_mul] at hh
  linarith only [hh]

theorem continuous_periodicEnergy (q : Fin ℓ → ℝ) :
    Continuous (periodicEnergy q (ℓ := ℓ)) := by
  unfold periodicEnergy
  apply continuous_finsetSum
  intro i _
  let D (y : Fin ℓ → ℝ) := neighborhoodRatio (y ((finRotate ℓ).symm i)) (y i)
  have hD : Continuous D := by unfold D neighborhoodRatio; fun_prop
  have h₀ (y : Fin ℓ → ℝ) : D y ≠ 0 := (neighborhoodRatio_pos _ _).ne'
  have hlog : Continuous (fun y ↦ Real.log (D y / 3)) :=
    (hD.div_const 3).log fun y ↦ div_ne_zero (h₀ y) (by norm_num)
  exact hlog.add (((continuous_const.div hD h₀).sub continuous_const).const_mul (q i))


end NHBandPoisson.DirectionRing

