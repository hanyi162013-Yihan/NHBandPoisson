module

public import NHBandPoisson.GinibreMatrixNormComparison
public import NHBandPoisson.GinibreLogDetTaylor
public import NHBandPoisson.GinibreAngularTaylorCoefficients

/-! Substituting the exponential expansion into the cubic trace polynomial preserves fourth-order accuracy. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem norm_ginibreAngularCubic_components_le (E A B C : M) {r e : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ e)
    (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r^2) (hC : ‖C‖ ≤ r^3)
    (hRem : ‖E-(A+B+C)‖ ≤ e*r^4) :
    let d := 3+e
    ‖E‖ ≤ d*r ∧ ‖E-A‖ ≤ d*r^2 ∧ ‖E-(A+B)‖ ≤ d*r^3 := by
  intro d
  have h4 : r^4 ≤ r^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hr'
  have h3 : r^3 ≤ r^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hr'
  have h2 : r^2 ≤ r := by
    rw [pow_two]
    exact mul_le_of_le_one_right hr hr'
  have hD : ‖E-(A+B)‖ ≤ (1+e)*r^3 := by
    rw [show E-(A+B) = (E-(A+B+C))+C by abel]
    have h := (norm_add_le _ _).trans (add_le_add hRem hC)
    nlinarith only [h,mul_le_mul_of_nonneg_left h4 he]
  have hE : ‖E-A‖ ≤ (2+e)*r^2 := by
    rw [show E-A = (E-(A+B))+B by abel]
    have h := (norm_add_le _ _).trans (add_le_add hD hB)
    nlinarith only [h,mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+e by positivity)]
  constructor
  · rw [show E = (E-A)+A by abel]
    have h := (norm_add_le _ _).trans (add_le_add hE hA)
    unfold d
    nlinarith only [h,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2+e by positivity)]
  · exact ⟨hE.trans (by unfold d; nlinarith only [sq_nonneg r]),
      hD.trans (by unfold d; nlinarith only [show 0 ≤ r^3 by positivity])⟩

theorem norm_ginibreAngularLogCubic_substitution_le (E X Y : M) (q : ℝ)
    {r e : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ e) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hA : ‖ginibreAngularDevLinear X Y‖ ≤ r)
    (hB : ‖ginibreAngularDevQuadratic X Y‖ ≤ r^2)
    (hC : ‖ginibreAngularDevCubic X Y‖ ≤ r^3)
    (hRem : ‖E-(ginibreAngularDevLinear X Y+ginibreAngularDevQuadratic X Y+
      ginibreAngularDevCubic X Y)‖ ≤ e*r^4) :
    let d := 3+e
    ‖ginibreAngularLogCubicInDeviation q E-
      (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+
        ginibreAngularLogCubic q X Y)‖ ≤
      (2*(k:ℝ)*(e+(d^2+2*d)+(d^3+d^2+d)))*r^4 := by
  intro d
  let A := ginibreAngularDevLinear X Y
  let B := ginibreAngularDevQuadratic X Y
  let C := ginibreAngularDevCubic X Y
  have hd : 0 ≤ d := by positivity
  obtain ⟨hE,hEA,hEAB⟩ := norm_ginibreAngularCubic_components_le E A B C hr hr' he hA hB hC hRem
  have hSq : ‖E^2-(A^2+(A*B+B*A))‖ ≤ (d^2+2*d)*r^4 := by
    have hEq : E^2-(A^2+(A*B+B*A)) = (E-(A+B))*E+A*(E-(A+B))+B*(E-A) := by
      noncomm_ring
    rw [hEq]
    calc
      _ ≤ ‖(E-(A+B))*E‖+‖A*(E-(A+B))‖+‖B*(E-A)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖E-(A+B)‖*‖E‖+‖A‖*‖E-(A+B)‖+‖B‖*‖E-A‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ (d*r^3)*(d*r)+r*(d*r^3)+r^2*(d*r^2) := by gcongr
      _ = _ := by ring
  have hCub : ‖E^3-A^3‖ ≤ (d^3+d^2+d)*r^4 := by
    have hEq : E^3-A^3 = (E-A)*(E*E)+A*(E-A)*E+(A*A)*(E-A) := by noncomm_ring
    rw [hEq]
    calc
      _ ≤ ‖(E-A)*(E*E)‖+‖A*(E-A)*E‖+‖(A*A)*(E-A)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖E-A‖*‖E*E‖+‖A*(E-A)‖*‖E‖+‖A*A‖*‖E-A‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ ‖E-A‖*(‖E‖*‖E‖)+(‖A‖*‖E-A‖)*‖E‖+(‖A‖*‖A‖)*‖E-A‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ (d*r^2)*((d*r)*(d*r))+(r*(d*r^2))*(d*r)+(r*r)*(d*r^2) := by gcongr
      _ = _ := by ring
  have hQ₀ : ‖1-(q:ℂ)‖ ≤ 2 := by
    have h := norm_sub_le (1:ℂ) (q:ℂ)
    rw [norm_one,Complex.norm_real,Real.norm_of_nonneg hq] at h
    linarith
  have hQ₁ : ‖(q:ℂ)-1/2‖ ≤ 2 := by
    have h := norm_sub_le (q:ℂ) (1/2:ℂ)
    rw [norm_div,norm_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hq] at h
    linarith
  have hQ₂ : ‖1/3-(q:ℂ)‖ ≤ 2 := by
    have h := norm_sub_le (1/3:ℂ) (q:ℂ)
    rw [norm_div,norm_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hq] at h
    linarith
  have hEq : ginibreAngularLogCubicInDeviation q E-
      (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+ginibreAngularLogCubic q X Y) =
      (1-(q:ℂ))*(E-(A+B+C)).trace +
        ((q:ℂ)-1/2)*(E^2-(A^2+(A*B+B*A))).trace + (1/3-(q:ℂ))*(E^3-A^3).trace := by
    unfold ginibreAngularLogCubicInDeviation ginibreAngularLogLinear ginibreAngularLogQuadratic ginibreAngularLogCubic
    simp only [Matrix.trace_add,Matrix.trace_sub,A,B,C]
    ring
  rw [hEq]
  have hTrace₁ := (norm_trace_le_card_mul_ginibreMatrixOperatorNorm (E-(A+B+C))).trans
    (mul_le_mul_of_nonneg_left hRem (by positivity))
  have hTrace₂ := (norm_trace_le_card_mul_ginibreMatrixOperatorNorm (E^2-(A^2+(A*B+B*A)))).trans
    (mul_le_mul_of_nonneg_left hSq (by positivity))
  have hTrace₃ := (norm_trace_le_card_mul_ginibreMatrixOperatorNorm (E^3-A^3)).trans
    (mul_le_mul_of_nonneg_left hCub (by positivity))
  calc
    _ ≤ ‖(1-(q:ℂ))*(E-(A+B+C)).trace‖ +
        ‖((q:ℂ)-1/2)*(E^2-(A^2+(A*B+B*A))).trace‖ + ‖(1/3-(q:ℂ))*(E^3-A^3).trace‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2*((k:ℝ)*(e*r^4))+2*((k:ℝ)*((d^2+2*d)*r^4))+
        2*((k:ℝ)*((d^3+d^2+d)*r^4)) := by
      simp only [norm_mul]
      gcongr
    _ = _ := by ring

end NHBandPoisson
