module

public import NHBandPoisson.CrossoverDefectProductWeight
public import NHBandPoisson.CrossoverDefectSetSum

/-! The absolute scalar defect-coordinate factors are summable over
all prescribed nonempty defect sets at bounded aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

def crossoverDefectCoordinateIntegral {n : ℕ} (D : Finset (Fin n)) (a B δ : ℝ) : ℝ≥0∞ :=
  let w (x : ℝ) := ENNReal.ofReal (Real.exp (-3*a*crossoverDefectPenalty x+B*|x|))
  ∫⁻ x : D → ℝ × ℝ in {x | ∀ i, δ≤|(x i).1| ∨ δ≤|(x i).2|}, ∏ i, (w (x i).1*w (x i).2)

theorem crossoverDefectCoordinateIntegral_normalized_le {n : ℕ} (D : Finset (Fin n))
    {c W B δ : ℝ} (hc : 0 < c) (hW : 1 ≤ W) (hB : 0 ≤ B) (hBa : B ≤ c*W) (hδ : 0 ≤ δ) :
    let C := 2 * (Real.exp B * (Real.sqrt (Real.pi/c)+2/c))^2/Real.pi
    (crossoverDefectCoordinateIntegral D (c*W) B δ).toReal/(Real.pi/W)^D.card ≤
      (C*Real.exp (-c*min (δ^2) δ*W))^D.card := by
  intro C
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have h := setLIntegral_crossoverDefectProductWeight_scaled_le (I := D) hc hW hB hBa hδ
  have hC : 0 ≤ C := by unfold C; positivity
  dsimp only at h
  rw [Fintype.card_coe] at h
  have hFinite : (ENNReal.ofReal (Real.pi/W))^D.card *
      (ENNReal.ofReal (C*Real.exp (-c*min (δ^2) δ*W)))^D.card ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hR := ENNReal.toReal_mono hFinite h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0≤Real.pi/W),
    ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_nonneg _))] at hR
  exact (div_le_iff₀ (by positivity : 0<(Real.pi/W)^D.card)).mpr (hR.trans_eq (mul_comm _ _))

theorem tendsto_crossoverDefectCoordinateSum_normalized (W : ℕ → ℝ) (L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) {A c δ B D : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hδ : 0 < δ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ) ≤ A*W n) (p : ℕ) :
    Tendsto (fun n ↦ (W n)^p*Real.exp (D*Real.sqrt (W n)) *
      ∑ S ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅,
        (crossoverDefectCoordinateIntegral S (c*W n) B δ).toReal/(Real.pi/(W n))^S.card)
      atTop (𝓝 0) := by
  let C := 2 * (Real.exp B * (Real.sqrt (Real.pi/c)+2/c))^2/Real.pi
  let a := c*min (δ^2) δ
  have hC : 0 ≤ C := by unfold C; positivity
  have ha : 0 < a := mul_pos hc (lt_min (by positivity) hδ)
  have hMajorant := tendsto_crossoverDefectSetSum_weighted W L hW hA hD hC ha hAspect p 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajorant ?_ ?_
  · filter_upwards [hW.eventually_ge_atTop 1] with n hn
    have hn' := zero_lt_one.trans_le hn
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ by positivity))
  · filter_upwards [hW.eventually_ge_atTop (max 1 (B/c))] with n hn
    have hn₁ := (le_max_left _ _).trans hn
    have hn' := zero_lt_one.trans_le hn₁
    have hBc : B ≤ c*W n := by
      rw [mul_comm c]
      exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hn)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold crossoverDefectSetSum
    apply Finset.sum_le_sum
    intro S _
    have h := crossoverDefectCoordinateIntegral_normalized_le S hc hn₁ hB hBc hδ.le
    dsimp only at h
    rw [show -c*min (δ^2) δ*W n = -a*W n by unfold a; ring] at h
    change _ ≤ (C*Real.exp (-a*W n))^S.card at h
    have hx : C ≤ C*W n := le_mul_of_one_le_right hC hn₁
    have hy : C*Real.exp (-a*W n) ≤ (C*W n)^1*Real.exp (-a*W n) := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)
    exact h.trans (pow_le_pow_left₀ (by positivity) hy _)

end NHBandPoisson
