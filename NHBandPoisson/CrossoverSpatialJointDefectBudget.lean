module

public import NHBandPoisson.CrossoverSpatialAngularDefectBudget
public import NHBandPoisson.CrossoverSpatialRadialAngularDefectTail

/-! Polynomial costs on angular defect sites can be paid from an
arbitrarily small share of the ordinary angular penalty. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

theorem eventually_crossoverAngularDefectPolynomial_le_exp
    (k p : ℕ) {B D σ r s : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ) (hr : 0 < r) (hs : 0 ≤ s)
    (W l : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (hRatio : ∀ᶠ n in atTop, (l n + 1 : ℝ) ≤ D * (W n : ℝ)) :
    ∀ᶠ n in atTop, (B * (1 + (l n + 1 : ℝ)) ^ 2 * (2 + s)) ^ p ≤
      Real.exp (σ * ((W n - k : ℕ) : ℝ) * r ^ 2) := by
  let a := σ * r ^ 2 / 2
  have ha : 0 < a := by positivity
  let C := (B * (1 + D) ^ 2 * (2 + s)) ^ p
  let q n := C * ((W n : ℝ) ^ (2 * p) * Real.exp (-a * (W n : ℝ)))
  have hW' : Tendsto (fun n => (W n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hQ : Tendsto q atTop (𝓝 0) := by
    simpa only [q, Function.comp_apply, Real.rpow_natCast, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * p : ℕ) : ℝ) a ha).comp hW').const_mul C)
  filter_upwards [hRatio, hW.eventually_ge_atTop 1, hW.eventually_ge_atTop (2 * k), hQ.eventually_lt_const zero_lt_one]
    with n hn hn₁ hk hnQ
  have hW₁ : (1 : ℝ) ≤ W n := by exact_mod_cast hn₁
  have hJ : 1 + (l n + 1 : ℝ) ≤ (1 + D) * (W n : ℝ) := by nlinarith only [hn, hW₁]
  have hkW : k ≤ W n := by omega
  have hN : (W n : ℝ) / 2 ≤ ((W n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkW]
    have h : (2 : ℝ) * k ≤ W n := by exact_mod_cast hk
    linarith only [h]
  have hQ' : C * ((W n : ℝ) ^ (2 * p)) ≤ Real.exp (a * (W n : ℝ)) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (-a * (W n : ℝ)))).mp
    rw [← Real.exp_add, show -a * (W n : ℝ) + a * (W n : ℝ) = 0 by ring, Real.exp_zero]
    rw [show Real.exp (-a * (W n : ℝ)) * (C * (W n : ℝ) ^ (2 * p)) = q n by unfold q; ring]
    exact hnQ.le
  calc
    _ ≤ (B * ((1 + D) * (W n : ℝ)) ^ 2 * (2 + s)) ^ p := by gcongr
    _ = C * (W n : ℝ) ^ (2 * p) := by
      unfold C
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ Real.exp (a * (W n : ℝ)) := hQ'
    _ ≤ _ := Real.exp_le_exp.mpr (by
      calc
        _ = (σ * r ^ 2) * ((W n : ℝ) / 2) := by unfold a; ring
        _ ≤ (σ * r ^ 2) * ((W n - k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN (by positivity)
        _ = _ := by ring)

set_option maxHeartbeats 2200000 in
theorem norm_prod_ginibreRingSpatialOrdinary_mul_defect_costs_le {l k p : ℕ}
    (hL : 3 ≤ l + 1) (n : ℕ) (z : Fin (l + 1) → Fin k → ℂ) (R : Fin (l + 1) → Matrix (Fin k) (Fin k) ℂ)
    (Y : Fin (l + 1) → ComplexUnitary (Fin k))
    {e δ qMax c σ r s H : ℝ} (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e) (hδ : 0 < δ) (heq : e ^ 2 ≤ qMax)
    (hR : ∀ i, (R i).PosSemidef) (hH : 0 ≤ H) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hc₀ : c ≤ (δ / (δ + qMax)) ^ k * Real.exp (-(8 * (k : ℝ) ^ 2) / 18) / 18)
    (hσ : 0 ≤ σ) (hCost : (H * (2 + s)) ^ p ≤ Real.exp (σ * (n : ℝ) * r ^ 2)) :
    let S := crossoverWishartRadiusDefectSites s R
    let T := crossoverAngularRadiusDefectSites r Y
    (∀ i ∉ S, (R i - (δ : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef) →
    let w := (∏ i ∈ S, (H * (1 + ‖R i‖)) ^ p) * ((H * (2 + s)) ^ p) ^ T.card
    ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) R Y i ^ n‖ * w) ≤
      ENNReal.ofReal ((∏ i, (R i + ((e ^ 2 : ℝ) : ℂ) • 1).det.re ^ n) *
        Real.exp (-(c - σ) * (n : ℝ) * ∑ i, ginibreRingAngularGap Y i)) *
        ∏ i, crossoverWishartRadiusDefectWeightWithPenalty s H (c * (n : ℝ) * (8 * (k : ℝ) ^ 2)) p (R i) := by
  intro S T hCone w
  let A := ∏ i, (R i + ((e ^ 2 : ℝ) : ℂ) • 1).det.re ^ n
  let E := ∑ i, ginibreRingAngularGap Y i
  let t := c * (n : ℝ) * (8 * (k : ℝ) ^ 2)
  let g := ∏ i ∈ S, (H * (1 + ‖R i‖)) ^ p
  let K := (H * (2 + s)) ^ p
  have hg : 0 ≤ g := Finset.prod_nonneg fun _ _ => by positivity
  have hK : 0 ≤ K := by positivity
  have hA : 0 ≤ A := Finset.prod_nonneg fun i _ => by
    exact pow_nonneg (Complex.nonneg_iff.mp
      ((hR i).add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e, rfl⟩))).det_nonneg).1 _
  have hOrd := norm_prod_ginibreRingSpatialOrdinary_le_global_angular_penalty hL n z R Y S he hz hδ heq hR hCone hc hc₀
  have hAng : K ^ T.card * Real.exp (-(c * (n : ℝ)) * E) ≤ Real.exp (-(c - σ) * (n : ℝ) * E) :=
    (crossoverAngularRadiusDefectSites_cost_mul_exp_le Y hr hK (mul_nonneg hσ (Nat.cast_nonneg n)) hCost).trans_eq
      (by congr 1; ring)
  rw [prod_crossoverWishartRadiusDefectWeightWithPenalty_eq (p := p) s H t hH R,
    ← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (A * (Real.exp (-c * (n : ℝ) * E) * (Real.exp t) ^ S.card)) * (g * K ^ T.card) :=
      mul_le_mul_of_nonneg_right hOrd (mul_nonneg hg (pow_nonneg hK _))
    _ = (A * ((Real.exp t) ^ S.card * g)) * (K ^ T.card * Real.exp (-(c * (n : ℝ)) * E)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hAng (by positivity : 0 ≤ A * ((Real.exp t) ^ S.card * g))).trans_eq
      (by ring)

end NHBandPoisson
