module

public import NHBandPoisson.GibbsComparison
public import NHBandPoisson.Asymptotic

/-! The quantitative scale of the reference log-mass tail. -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

private theorem sq_div_le_sqrt_arg {W x : ℝ} (hW : 1 ≤ W) (hx : 1 ≤ x) :
    1 / W ≤ Real.sqrt (x / W) := by
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hi₀ : 0 ≤ 1 / W := by positivity
  have hi₁ : 1 / W ≤ 1 := (div_le_iff₀ hW₀).2 (by simpa)
  have hi₂ : 1 / W ≤ x / W := div_le_div_of_nonneg_right hx hW₀.le
  rw [← sq_le_sq₀ hi₀ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  exact (by nlinarith only [mul_nonneg hi₀ (sub_nonneg.mpr hi₁)] :
    (1 / W) ^ 2 ≤ 1 / W).trans hi₂

theorem gibbsIncrementRadius_le_logScale {δ W L D x : ℝ}
    (hδ : 0 < δ) (hW : 1 ≤ W) (hL : 0 ≤ L) (hD : 0 ≤ D) (hx : 1 ≤ x) :
    gibbsIncrementRadius δ W L (D * x) ≤
      (1000 * (2 * L + Real.sqrt (28 * D)) / δ) * Real.sqrt (x / W) := by
  have hroot : Real.sqrt (28 * (D * x) / W) =
      Real.sqrt (28 * D) * Real.sqrt (x / W) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 28 * D)]
    congr 1
    ring
  unfold gibbsIncrementRadius
  rw [hroot, div_mul_eq_mul_div, mul_assoc 1000, add_mul]
  apply div_le_div_of_nonneg_right _ hδ.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  calc
    2 * L / W = (2 * L) * (1 / W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_div_le_sqrt_arg hW hx) (by positivity)

/-- With score parameter D log N, the bound from the inverse Hessian has
the log-mass scale C(t+t²), where t = sqrt(N log N)/W. -/
theorem gibbsBondSumBound_logMassScale {δ C L D : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D)
    {W ℓ : ℕ} (hW : 1 ≤ W) (hlog : 1 ≤ Real.log ((W * ℓ : ℕ) : ℝ)) :
    let X := Real.log ((W * ℓ : ℕ) : ℝ)
    let K := 1000 * (2 * L + Real.sqrt (28 * D)) / δ
    2 * gibbsBondSumBound (Finset.univ : Finset (Fin ℓ)) δ C W L
        (gibbsIncrementRadius δ W L (D * X)) (D * X) ≤
      logMassScaleWithQuadratic 1 (2 * (C * K ^ 2 + L + Real.sqrt (28 * D)) / (2 * δ / 9)) W ℓ := by
  dsimp only
  let X := Real.log ((W * ℓ : ℕ) : ℝ)
  let K := 1000 * (2 * L + Real.sqrt (28 * D)) / δ
  let d := 2 * δ / 9
  let t := Real.sqrt (((W * ℓ : ℕ) : ℝ) * X) / (W : ℝ)
  let s := Real.sqrt (X / (W : ℝ))
  let R := gibbsIncrementRadius δ W L (D * X)
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hw₀ : (0 : ℝ) < W := zero_lt_one.trans_le hw
  have hX : 0 ≤ X := zero_le_one.trans hlog
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have ht2 : t ^ 2 = (ℓ : ℝ) * (X / (W : ℝ)) := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  have hR : R ≤ K * s := gibbsIncrementRadius_le_logScale hδ hw hL hD hlog
  have hR₀ : 0 ≤ R := by unfold R gibbsIncrementRadius; positivity
  have hRsq : R ^ 2 ≤ K ^ 2 * (X / (W : ℝ)) := by
    have he := (sq_le_sq₀ hR₀ (mul_nonneg hK hs)).2 hR
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at he
  have hp : Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) / d ^ 2)) = (ℓ : ℝ) / d := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by positivity), div_pow (ℓ : ℝ), pow_two (ℓ : ℝ), ← mul_div_assoc]
  have hq : Real.sqrt (28 * ((ℓ : ℝ) / d ^ 2) * (D * X) / W) =
      Real.sqrt (28 * D) / d * t := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by positivity), mul_pow, div_pow (Real.sqrt (28 * D)),
      Real.sq_sqrt (by positivity), ht2]
    ring
  have he : C * R ^ 2 + L / (W : ℝ) ≤ (C * K ^ 2 + L) * (X / (W : ℝ)) := by
    rw [add_mul, ← mul_div_assoc L]
    have hX₁ : 1 ≤ X := hlog
    exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hRsq hC)
      (div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ hL) hw₀.le)
  change 2 * gibbsBondSumBound (Finset.univ : Finset (Fin ℓ)) δ C W L R (D * X) ≤
    (2 * (C * K ^ 2 + L + Real.sqrt (28 * D)) / d) * (t + 1 * t ^ 2)
  unfold gibbsBondSumBound
  rw [Finset.card_univ, Fintype.card_fin]
  change 2 * ((C * R ^ 2 + L / (W : ℝ)) * Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) / d ^ 2)) +
      Real.sqrt (28 * ((ℓ : ℝ) / d ^ 2) * (D * X) / W)) ≤ _
  rw [hp, hq, one_mul]
  calc
    _ ≤ 2 * (((C * K ^ 2 + L) * (X / (W : ℝ))) * ((ℓ : ℝ) / d) +
        Real.sqrt (28 * D) / d * t) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_right he (div_nonneg (Nat.cast_nonneg _) hd.le)) _)
        (by norm_num)
    _ = 2 * ((C * K ^ 2 + L) / d * t ^ 2 + Real.sqrt (28 * D) / d * t) := by rw [ht2]; ring
    _ ≤ _ := by
      have h1 : 0 ≤ (C * K ^ 2 + L) / d * t := by positivity
      have h2 : 0 ≤ Real.sqrt (28 * D) / d * t ^ 2 := by positivity
      linarith only [show
          2 * (C * K ^ 2 + L + Real.sqrt (28 * D)) / d * (t + t ^ 2) =
            2 * ((C * K ^ 2 + L) / d * t ^ 2 + Real.sqrt (28 * D) / d * t +
              ((C * K ^ 2 + L) / d * t + Real.sqrt (28 * D) / d * t ^ 2)) by ring, h1, h2]

end NHBandPoisson
