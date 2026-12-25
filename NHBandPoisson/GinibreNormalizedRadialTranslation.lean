module

public import NHBandPoisson.GinibreRadialTruncation

/-! The normalized one-site radial integral and its Wishart replacement. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

theorem norm_ginibreNormalizedRadialTranslation_sub_le (n : ℕ) (hk : 0 < k)
    (P : M → ℂ) (hP : Differentiable ℂ P) (E : M) (p : ℕ) (hp : 4*p ≤ k+n)
    {a b q t ε C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hCone : (k:ℝ)*(2*a) < 1-q) (hE : ‖E‖ ≤ b/2) (hC : 0 ≤ C)
    (hε : 0 < ε) (hε' : ε < 1) (hTail : 4*ε+(k:ℝ)^3*b ≤ a)
    (ht : 0 < t) (ht' : t < 1)
    (hNear : (k:ℝ)*(2*a+(k:ℝ)^3*b) ≤ 1/2)
    (hFace : (k:ℝ)^2*t+(k:ℝ)^3*b < a)
    (hGrow : ∀ A : M, ‖P A‖ ≤ C*(1+‖A‖)^p) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    let K := ((1/2:ℝ)^k)⁻¹^k *
      Real.exp (w*((k:ℝ)*(b+(k:ℝ)^3*b)-(k:ℝ)-ginibreWishartScalarGap t))*(C*(2+2*a+b)^p)
    let N := (ginibreScaledWishartDensityConstant w k n).toReal
    ‖N • (∫ x in ginibreRadialCone k q, ginibreComplexRadialWeight w n P
        (hermitianMatrixOfCoordinates x+E)) - ∫ A, P A ∂ginibreScaledWishartLaw w (k+n) k‖ ≤
      N*((2*a)^(k*k-1)*(K+K)*((k*k:ℕ):ℝ)*(b/2)) +
        2*(ginibreRadialTruncationBound (k+n) k p C b ε).toReal := by
  intro w K N
  let f := ginibreComplexRadialWeight w n P
  let B := ginibreRadialBox k a
  let D := ginibreRadialCone k q
  let D₀ := ginibreRadialCone k 0
  let U (D : Set H) (E : M) := ∫ x in D, f (hermitianMatrixOfCoordinates x+E)
  let T := (ginibreRadialTruncationBound (k+n) k p C b ε).toReal
  have hw : 0 < w := Nat.cast_pos.mpr (by omega)
  have hQ : 0 ≤ C*(2+2*a+b)^p := by positivity
  have hPoly (A : M) (hA : ‖A‖ ≤ 1+2*a+b) : ‖P A‖ ≤ C*(2+2*a+b)^p := by
    exact (hGrow A).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
  have hBox := norm_integral_ginibreRadialBox_translate_sub_le hk n P hP E ha hb ht ht'
    hNear hFace hE hQ hPoly
  have hTail₁ : N*‖U D E-U B E‖ ≤ T :=
    norm_ginibreRadialConeIntegral_sub_box_le n hk P hP.continuous E p hp ha.le hb hq
      hCone (hE.trans (by linarith)) hC hε hε' hTail hGrow
  have hTail₀ : N*‖U D₀ 0-U B 0‖ ≤ T :=
    norm_ginibreRadialConeIntegral_sub_box_le n hk P hP.continuous 0 p hp ha.le hb (by norm_num)
      (by linarith) (by simpa using hb) hC hε hε' hTail hGrow
  have hBox' : ‖U B E-U B 0‖ ≤ (2*a)^(k*k-1)*(K+K)*((k*k:ℕ):ℝ)*(b/2) := by
    simpa only [U,B,f,w,K,add_zero] using hBox
  rw [integral_ginibreScaledWishartLaw_eq_radialWeight w hw n P hP.continuous.measurable]
  have hWish : (∫ x in D₀, f (hermitianMatrixOfCoordinates x)) = U D₀ 0 := by
    simp only [U,add_zero]
  rw [hWish,← smul_sub,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  change N*‖U D E-U D₀ 0‖ ≤ _
  calc
    _ ≤ N*(‖U D E-U B E‖+ (‖U B E-U B 0‖+‖U D₀ 0-U B 0‖)) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      refine (norm_sub_le_norm_sub_add_norm_sub _ (U B E) _).trans ?_
      refine add_le_add le_rfl ((norm_sub_le_norm_sub_add_norm_sub _ (U B 0) _).trans ?_)
      rw [norm_sub_rev (U B 0)]
    _ ≤ _ := by
      rw [mul_add,mul_add]
      linarith only [hTail₁,hTail₀,mul_le_mul_of_nonneg_left hBox' (show 0 ≤ N from ENNReal.toReal_nonneg)]

end NHBandPoisson
