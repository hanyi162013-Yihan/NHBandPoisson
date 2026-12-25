module

public import NHBandPoisson.Energy

/-! Uniform growth and curvature bounds for the ring energy used in (6.1). -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem one_le_neighborhoodRatio (x y : ℝ) : 1 ≤ neighborhoodRatio x y := by
  unfold neighborhoodRatio
  linarith [Real.exp_pos (-x), Real.exp_pos y]

private theorem localEnergy_lower {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (x y : ℝ) :
    (max (-x) 0 + max y 0) / 2 - (Real.log 3 + 1) ≤ localEnergy s x y := by
  let D := neighborhoodRatio x y
  have hD : 0 < D := neighborhoodRatio_pos x y
  have hD₁ : 1 ≤ D := one_le_neighborhoodRatio x y
  have hlog₀ : 0 ≤ Real.log D := Real.log_nonneg hD₁
  have hx : -x ≤ Real.log D := by
    rw [← Real.log_exp (-x)]
    apply Real.log_le_log (Real.exp_pos _)
    unfold D neighborhoodRatio
    linarith [Real.exp_pos y]
  have hy : y ≤ Real.log D := by
    rw [← Real.log_exp y]
    apply Real.log_le_log (Real.exp_pos _)
    unfold D neighborhoodRatio
    linarith [Real.exp_pos (-x)]
  have hmax := add_le_add (max_le hx hlog₀) (max_le hy hlog₀)
  have hnonneg : 0 ≤ s * (3 / D) := mul_nonneg hs₀ (div_nonneg (by norm_num) hD.le)
  change _ ≤ Real.log (D / 3) + s * (3 / D - 1)
  rw [Real.log_div hD.ne' (by norm_num)]
  linarith

private theorem max_neg_add_max_eq_abs (x : ℝ) : max (-x) 0 + max x 0 = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · simp only [max_eq_right (neg_nonpos.mpr hx), max_eq_left hx, zero_add, abs_of_nonneg hx]
  · simp only [max_eq_left (neg_nonneg.mpr hx.le), max_eq_right hx.le, add_zero,
      abs_of_nonpos hx.le]

/-- A linear lower bound in the total absolute increment, uniformly in the ring length. -/
theorem periodicEnergy_lower {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    {ℓ : ℕ} (x : Fin ℓ → ℝ) :
    (∑ i, |x i|) / 2 - (ℓ : ℝ) * (Real.log 3 + 1) ≤ periodicEnergy s x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    localEnergy_lower hs₀ hs₁ (x ((finRotate ℓ).symm i)) (x i)
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Finset.sum_add_distrib, Equiv.sum_comp _ (fun i ↦ max (-x i) 0),
    ← Finset.sum_add_distrib] at h
  simpa only [max_neg_add_max_eq_abs, periodicEnergy, div_eq_mul_inv] using h

/-- The same directional curvature estimate allows an absent neighbor,
represented by a zero coefficient in the local row variance. -/
theorem ratioEnergyDirectionalCurvature_abs_le {s l r : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hl : 0≤l) (hr : 0≤r) (u v : ℝ) :
    let D := 1+l+r
    |ratioEnergyCurvature s D*((-u)*l+v*r)^2+ratioEnergySlope s D*(u^2*l+v^2*r)|≤7*(u^2+v^2) := by
  intro D
  let a := l / D
  let b := r / D
  let q := s / D
  have hD₁ : 1≤D := by dsimp [D]; linarith
  have hD : 0<D := zero_lt_one.trans_le hD₁
  have hq₀ : 0 ≤ q := div_nonneg hs₀ hD.le
  have hq₁ : q ≤ 1 := (div_le_one hD).2 (hs₁.trans hD₁)
  have ha : 0 ≤ a := div_nonneg hl hD.le
  have hb : 0 ≤ b := div_nonneg hr hD.le
  have hab : a + b ≤ 1 := by
    change l / D + r / D ≤ 1
    rw [← add_div, div_le_one hD]
    dsimp [D]
    linarith
  have haw : 0 ≤ a * u ^ 2 + b * v ^ 2 := by positivity
  have hweight : a * u ^ 2 + b * v ^ 2 ≤ u ^ 2 + v ^ 2 := by
    have ha₁ : a ≤ 1 := by linarith
    have hb₁ : b ≤ 1 := by linarith
    simpa only [one_mul] using add_le_add
      (mul_le_mul_of_nonneg_right ha₁ (sq_nonneg u))
      (mul_le_mul_of_nonneg_right hb₁ (sq_nonneg v))
  have hsq : (-a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) haw,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u + v))]
  have hform : ratioEnergyCurvature s D*((-u)*l+v*r)^2+ratioEnergySlope s D*(u^2*l+v^2*r) =
      (6 * q - 1) * (-a * u + b * v) ^ 2 +
        (1 - 3 * q) * (a * u ^ 2 + b * v ^ 2) := by
    change (-1 / D ^ 2 + 6 * s / D ^ 3) * ((-u) * l + v * r) ^ 2 +
       (1 / D - 3 * s / D ^ 2) * (u ^ 2 * l + v ^ 2 * r) = _
    dsimp only [a, b, q]
    field_simp [hD.ne']
    ring
  have h₁ : |6 * q - 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |1 - 3 * q| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hform]
  calc
    _ ≤ |6 * q - 1| * (-a * u + b * v) ^ 2 + |1 - 3 * q| * (a * u ^ 2 + b * v ^ 2) := by
      have habs := abs_add_le ((6 * q - 1) * (-a * u + b * v) ^ 2)
        ((1 - 3 * q) * (a * u ^ 2 + b * v ^ 2))
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (-a * u + b * v)), abs_of_nonneg haw] at habs
      exact habs
    _ ≤ 5 * (u ^ 2 + v ^ 2) + 2 * (u ^ 2 + v ^ 2) :=
      add_le_add
        (mul_le_mul h₁ (hsq.trans hweight) (sq_nonneg _) (by norm_num))
        (mul_le_mul h₂ hweight haw (by norm_num))
    _ = _ := by ring

private theorem localEnergyCurvature_abs_le {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (x y u v : ℝ) :
    |localEnergyCurvature s x y u v|≤7*(u^2+v^2) :=
  ratioEnergyDirectionalCurvature_abs_le hs₀ hs₁ (Real.exp_nonneg (-x)) (Real.exp_nonneg y) u v

/-- The directional second derivative is globally bounded by the squared
Euclidean norm of the direction, uniformly in the ring length. -/
theorem periodicEnergyCurvature_abs_le {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    {ℓ : ℕ} (x h : Fin ℓ → ℝ) :
    |periodicEnergyCurvature s x h| ≤ 14 * (∑ i, h i ^ 2) := by
  let e := (finRotate ℓ).symm
  let f (i : Fin ℓ) := localEnergyCurvature s (x (e i)) (x i) (h (e i)) (h i)
  change |∑ i, f i| ≤ _
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 7 * (h (e i) ^ 2 + h i ^ 2) := Finset.sum_le_sum fun i _ ↦
      localEnergyCurvature_abs_le hs₀ hs₁ _ _ _ _
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp e (fun i ↦ h i ^ 2)]
      ring

end NHBandPoisson
