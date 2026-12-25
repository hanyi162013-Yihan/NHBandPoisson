module

public import NHBandPoisson.CrossoverSourceAngularCrossExpansion
public import NHBandPoisson.CrossoverSourceCompactChartClosure

/-! The exact translated radial angular exponent splits into the
linear traceless quadratic contraction and the scaled orbital average,
with a summable cubic error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

local notation "G" => ComplexUnitary (Fin k)

set_option maxHeartbeats 4200000 in
theorem exists_norm_crossoverSourceCompactRadialExponent_sub_le_anchored (hk : 0 < k) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (u₀ : G) (l : ℕ), 3 ≤ l + 1 →
      ∀ (a : ℂ) (ε : ℝ) (w : ℂ) (d : Fin k → ℂ), (Matrix.diagonal d).trace = 0 →
      ∀ (ξ : Fin (l + 1) → M), ∀ hHerm : ∀ i, (ξ i).IsHermitian,
      ∀ r : ℝ, 0 ≤ r → r ≤ δ → (∀ i, ginibreMatrixOperatorNorm (ξ i) ≤ r) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ = 1 →
      let D := Matrix.diagonal d
      let p := (finRotate (l + 1)).symm
      let U (i : Fin (l + 1)) := u₀ * ginibreGroupIntervalProduct γ 0 i.val
      let Γ i := ginibreRingRadialAngularFactor U i
      let X := w * ∑ i, ((ginibreRingRadialShift (fun j ↦ a + (ε : ℂ) * d j) U i).trace -
        (ginibreRingRadialShift (fun _ ↦ a) U i).trace)
      let Y := w * (ε : ℂ) * ∑ i, (ginibreMicroscopicLinearSource a D (U i) *
        crossoverSourceAngularInverseQuadratic (ξ (p i)) (ξ i)).trace
      let Z := (∑ i, (ginibreConjugatedSource D (U i) * (Γ i)⁻¹ * Dᴴ).trace) / (l + 1 : ℂ)
      ‖X - Y - (w * (ε : ℂ)^2 * (l + 1 : ℂ)) * Z‖ ≤
        C * ‖a‖ * ‖D‖ * ‖w * (ε : ℂ)‖ * ((l + 1 : ℝ) * r^3) := by
  obtain ⟨δ, hδ, C, hC, hExp⟩ := exists_norm_crossoverSource_angularTrace_sub_quadratic_le (k := k) hk
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro u₀ l hl a ε w d hD ξ hHerm r hr hrδ hSize γ hClosed D p U Γ X Y Z
  have hStep (i : Fin (l + 1)) : U (finRotate (l + 1) i) = U i * ginibreHermitianExponential (ξ i) (hHerm i) := by
    unfold U
    have h := crossoverSourceCompact_cyclicPrefix_step γ hClosed i
    change ginibreGroupIntervalProduct γ 0 (finRotate (l+1) i).val =
      ginibreGroupIntervalProduct γ 0 i.val * γ i at h
    rw [h,mul_assoc]
  let A := ∑ i, ((ginibreRingRadialShift (fun j ↦ a + (ε : ℂ) * d j) U i).trace -
    (ginibreRingRadialShift (fun _ ↦ a) U i).trace)
  let B := ∑ i, (ginibreMicroscopicLinearSource a D (U i) *
    crossoverSourceAngularInverseQuadratic (ξ (p i)) (ξ i)).trace
  let Q := ∑ i, (ginibreConjugatedSource D (U i) * (Γ i)⁻¹ * Dᴴ).trace
  have hBound : ‖A - (ε : ℂ) * B - (ε : ℂ)^2 * Q‖ ≤
      C * ‖a‖ * ‖D‖ * |ε| * ((l + 1 : ℝ) * r^3) := by
    have h := hExp hl a ε d hD U ξ hHerm hStep (fun _ ↦ r)
      (fun _ ↦ ⟨hr,hrδ⟩) (fun i ↦ ⟨hSize _,hSize i⟩)
    simpa [A, B, Q, D, p, Γ, nsmul_eq_mul, Nat.cast_add] using h
  have hEq : X - Y - (w * (ε : ℂ)^2 * (l + 1 : ℂ)) * Z =
      w * (A - (ε : ℂ) * B - (ε : ℂ)^2 * Q) := by
    have hL : (l + 1 : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero l)
    change w * A - w * (ε : ℂ) * B - (w * (ε : ℂ)^2 * (l + 1 : ℂ)) * (Q / (l + 1 : ℂ)) = _
    field_simp
  rw [hEq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hBound (norm_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 4200000 in
theorem exists_norm_crossoverSourceCompactRadialExponent_sub_le (hk : 0 < k) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (l : ℕ), 3 ≤ l + 1 →
      ∀ (a : ℂ) (ε : ℝ) (w : ℂ) (d : Fin k → ℂ), (Matrix.diagonal d).trace = 0 →
      ∀ (ξ : Fin (l + 1) → M), ∀ hHerm : ∀ i, (ξ i).IsHermitian,
      ∀ r : ℝ, 0 ≤ r → r ≤ δ → (∀ i, ginibreMatrixOperatorNorm (ξ i) ≤ r) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ = 1 →
      let D := Matrix.diagonal d
      let p := (finRotate (l + 1)).symm
      let U (i : Fin (l + 1)) := ginibreGroupIntervalProduct γ 0 i.val
      let Γ i := ginibreRingRadialAngularFactor U i
      let X := w * ∑ i, ((ginibreRingRadialShift (fun j ↦ a + (ε : ℂ) * d j) U i).trace -
        (ginibreRingRadialShift (fun _ ↦ a) U i).trace)
      let Y := w * (ε : ℂ) * ∑ i, (ginibreMicroscopicLinearSource a D (U i) *
        crossoverSourceAngularInverseQuadratic (ξ (p i)) (ξ i)).trace
      let Z := (∑ i, (ginibreConjugatedSource D (U i) * (Γ i)⁻¹ * Dᴴ).trace) / (l + 1 : ℂ)
      ‖X - Y - (w * (ε : ℂ)^2 * (l + 1 : ℂ)) * Z‖ ≤
        C * ‖a‖ * ‖D‖ * ‖w * (ε : ℂ)‖ * ((l + 1 : ℝ) * r^3) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := exists_norm_crossoverSourceCompactRadialExponent_sub_le_anchored (k:=k) hk
  exact ⟨δ,C,hδ,hC,by simpa only [one_mul] using h (1:G)⟩

end NHBandPoisson
