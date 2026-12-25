module

public import NHBandPoisson.CrossoverOrdinarySourceLogWidth

/-! Uniform regular-chart comparison of the combined ordinary and pin
exponents at the microscopic scale. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F

set_option maxHeartbeats 2500000 in
theorem norm_crossoverSpatialOrdinarySourceLog_sub_le_inv_width
    {J : Type*} [Fintype J] [Nonempty J] (n W : ℕ) (hW : 0 < W) (hn : n ≤ W)
    {t U B δ : ℝ} (ht : 0 ≤ t) (hScale : (W : ℝ) * t * Fintype.card J = 1)
    (D A : M) (F₀ S R V : J → M) (Y : J → G) (a : J → ℂ)
    (hTrace : A.trace = D.trace) (hF₀ : ∀ i, IsUnit (F₀ i).det)
    (hU : 1 ≤ U) (hD : ‖D‖ ≤ U) (hA : ‖A‖ ≤ U)
    (hDa : ∀ i, ‖D - a i • (1 : M)‖ ≤ U) (hAa : ∀ i, ‖A - a i • (1 : M)‖ ≤ U)
    (hF : ∀ i, ‖F₀ i‖ ≤ U) (hY : ∀ i, ‖(Y i).val‖ ≤ 1) (hV : ∀ i, ‖V i‖ ≤ U)
    (hδ : ∀ i, ‖R i - 1‖ + ‖V i - (Y i).val‖ + ‖(S i)⁻¹ - (F₀ i)⁻¹‖ ≤ δ)
    (hSmall : t * B ≤ 1 / 2) :
    let D' (i : J) := D - a i • (1 : M)
    let A' (i : J) := A - a i • (1 : M)
    let Q₀ (i : J) := R i * D * V i * Dᴴ * (Y i).valᴴ
    let Q₁ (i : J) := R i * D' i * V i * (D' i)ᴴ * (Y i).valᴴ
    let H₀ (i : J) := (Aᴴ * F₀ i * A * (S i)⁻¹).trace
    let H₁ (i : J) := ((A' i)ᴴ * F₀ i * A' i * (S i)⁻¹).trace
    (∀ i, ‖Q₀ i‖ ≤ B) → (∀ i, ‖Q₁ i‖ ≤ B) →
    ‖crossoverArcOrdinarySourceLog n W t Q₁ H₁ - crossoverArcOrdinarySourceLog n W t Q₀ H₀‖ ≤
      2 * ((2 * (k + 1 : ℝ) * B ^ 2 + ((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * B) / W) +
        2 * (k + 1 : ℝ) * U ^ 3 * δ := by
  intro D' A' Q₀ Q₁ H₀ H₁ hQ₀ hQ₁
  let T₀ := (W : ℂ) * (t : ℂ) * ∑ i, ((Q₀ i).trace - H₀ i)
  let T₁ := (W : ℂ) * (t : ℂ) * ∑ i, ((Q₁ i).trace - H₁ i)
  let E := (2 * (k + 1 : ℝ) * B ^ 2 + ((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * B) / W
  have hLog₀ : ‖crossoverArcOrdinarySourceLog n W t Q₀ H₀ - T₀‖ ≤ E :=
    norm_crossoverArcOrdinarySourceLog_sub_trace_le_inv_width n W hW hn ht hScale Q₀ H₀ hQ₀ hSmall
  have hLog₁ : ‖crossoverArcOrdinarySourceLog n W t Q₁ H₁ - T₁‖ ≤ E :=
    norm_crossoverArcOrdinarySourceLog_sub_trace_le_inv_width n W hW hn ht hScale Q₁ H₁ hQ₁ hSmall
  have hT : ‖T₁ - T₀‖ ≤ 2 * (k + 1 : ℝ) * U ^ 3 * δ := by
    have hSite₀ (i : J) :
        (Q₀ i).trace - H₀ i = crossoverSpatialPrelimitExponent D A (F₀ i) (S i) (R i) (V i) (Y i) := by
      unfold Q₀ H₀ crossoverSpatialPrelimitExponent
      rw [Matrix.trace_mul_comm _ (Y i).valᴴ]
      noncomm_ring
    have hSite₁ (i : J) :
        (Q₁ i).trace - H₁ i = crossoverSpatialPrelimitExponent (D' i) (A' i) (F₀ i) (S i) (R i) (V i) (Y i) := by
      unfold Q₁ H₁ crossoverSpatialPrelimitExponent
      rw [Matrix.trace_mul_comm _ (Y i).valᴴ]
      noncomm_ring
    unfold T₀ T₁
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ht]
    simp only [hSite₀, hSite₁]
    have hLocal := norm_sum_crossoverSpatialPrelimitExponent_translate_le D A F₀ S R V Y a
      hTrace hF₀ hU hD hA hDa hAa hF hY hV
    have hDev : (∑ i, (‖R i - 1‖ + ‖V i - (Y i).val‖ + ‖(S i)⁻¹ - (F₀ i)⁻¹‖)) ≤
        (Fintype.card J : ℝ) * δ :=
      (Finset.sum_le_sum fun i _ => hδ i).trans_eq (by simp [nsmul_eq_mul])
    have hSum := hLocal.trans (mul_le_mul_of_nonneg_left hDev
      (show 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) * U ^ 3 by positivity))
    calc
      _ ≤ (W : ℝ) * t * ((2 * (k + 1 : ℝ) * U ^ 3) * ((Fintype.card J : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_succ] using hSum) (by positivity)
      _ = _ := by
        rw [show (W : ℝ) * t * ((2 * (k + 1 : ℝ) * U ^ 3) * ((Fintype.card J : ℝ) * δ)) =
          ((W : ℝ) * t * Fintype.card J) * (2 * (k + 1 : ℝ) * U ^ 3 * δ) by ring, hScale, one_mul]
  let η₀ := crossoverArcOrdinarySourceLog n W t Q₀ H₀
  let η₁ := crossoverArcOrdinarySourceLog n W t Q₁ H₁
  change ‖η₁ - η₀‖ ≤ 2 * E + 2 * (k + 1 : ℝ) * U ^ 3 * δ
  rw [show η₁ - η₀ = (η₁ - T₁) + (T₁ - T₀) - (η₀ - T₀) by ring]
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hLog₁ hT)) hLog₀)).trans_eq
    (by ring)

end NHBandPoisson
