module

public import NHBandPoisson.GinibreNormalizedRadialTranslation

/-! A fixed radial displacement radius gives exponential accuracy uniformly in the bulk. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem ginibreRadialTruncationBound_toReal (W k p : ℕ) {C b : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (ε : ℝ) :
    let η := (k:ℝ)^3*b
    (ginibreRadialTruncationBound W k p C b ε).toReal =
      (C*(1+b+η)^p * (Real.exp (4*(k:ℝ)*(p:ℝ)))^(1/2:ℝ) * (4*(k:ℝ)^2)^(1/2:ℝ)) *
        Real.exp ((W:ℝ)*((k:ℝ)*(b+η)-ginibreWishartTwoSidedRate ε/2)) := by
  intro η
  have hη : 0 ≤ (k:ℝ)^3*b := by positivity
  unfold ginibreRadialTruncationBound
  simp only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ C*(1+b+(k:ℝ)^3*b)^p by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ 4*(k:ℝ)^2 *
      Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ)) by positivity)]
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _)]
  simp_rw [← Real.exp_mul]
  rw [show (W:ℝ)*(k:ℝ)*(b+(k:ℝ)^3*b) =
    (W:ℝ)*((k:ℝ)*(b+η)) by unfold η; ring]
  rw [show (W:ℝ)*((k:ℝ)*(b+η)-ginibreWishartTwoSidedRate ε/2) =
    (W:ℝ)*((k:ℝ)*(b+η))+(-ginibreWishartTwoSidedRate ε*(W:ℝ))*(1/2) by ring,Real.exp_add]
  dsimp [η]
  ring

/-- One-site complex radial translation with an exponentially small error.
The constants work uniformly over the displacement, the bulk parameter,
and all entire insertions with the given polynomial bound. -/
theorem exists_norm_ginibreNormalizedRadialTranslation_le_exp (hk : 0 < k)
    (p : ℕ) {C qMax : ℝ} (hC : 0 ≤ C) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ b > 0, ∃ σ > 0, ∃ D > 0, ∀ (n : ℕ), 4*p ≤ k+n →
      ∀ (P : M → ℂ), Differentiable ℂ P → (∀ A, ‖P A‖ ≤ C*(1+‖A‖)^p) →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qMax → ∀ E : M, ‖E‖ ≤ b →
      let w : ℝ := ((k+n:ℕ):ℝ)
      ‖(ginibreScaledWishartDensityConstant w k n).toReal •
          (∫ x in ginibreRadialCone k q, ginibreComplexRadialWeight w n P
            (hermitianMatrixOfCoordinates x+E)) - ∫ A, P A ∂ginibreScaledWishartLaw w (k+n) k‖ ≤
        D*Real.exp (-σ*w) := by
  let h : ℝ := k
  have hh : 0 < h := Nat.cast_pos.mpr hk
  have hh₁ : 1 ≤ h := by
    change (1:ℝ) ≤ (k:ℝ)
    exact_mod_cast (show 1 ≤ k from hk)
  let a := (1-qMax)/(8*h)
  let t := a/(4*h^2)
  let ε := a/8
  have ha : 0 < a := div_pos (sub_pos.mpr hqMax) (by positivity)
  have ha₀ : h*a=(1-qMax)/8 := by unfold a; field_simp
  have ha₁ : a ≤ 1/8 := by
    have h := mul_le_mul_of_nonneg_right hh₁ ha.le
    linarith only [h,ha₀,hqMax₀]
  have ht : 0 < t := by positivity
  have ht₀ : h^2*t=a/4 := by unfold t; field_simp
  have ht₁ : t < 1 := by
    have hK : 1 ≤ h^2 := one_le_pow₀ hh₁
    have h := mul_le_mul_of_nonneg_right hK ht.le
    linarith only [ha₁,ht₀,h]
  have hε : 0 < ε := by positivity
  have hε₁ : ε < 1 := by dsimp [ε]; linarith
  let g := ginibreWishartScalarGap t
  let r := ginibreWishartTwoSidedRate ε
  have hg : 0 < g := ginibreWishartScalarGap_pos ht ht₁
  have hr : 0 < r := ginibreWishartTwoSidedRate_pos hε hε₁
  let b := min (a/(4*h^3)) (min (g/(4*h*(1+h^3))) (r/(4*h*(1+h^3))))
  let η := h^3*b
  let J := h*(b+η)
  let σ := min (g/2) (r/4)
  have hb : 0 < b := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη : 0 ≤ η := by positivity
  have hη₀ : η ≤ a/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*h^3)).mp
      (show b ≤ a/(4*h^3) from min_le_left _ _)
    dsimp [η]
    linarith only [h]
  have hJg : J ≤ g/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*h*(1+h^3))).mp
      (show b ≤ g/(4*h*(1+h^3)) from (min_le_right _ _).trans (min_le_left _ _))
    dsimp [J,η]
    linarith only [h]
  have hJr : J ≤ r/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*h*(1+h^3))).mp
      (show b ≤ r/(4*h*(1+h^3)) from (min_le_right _ _).trans (min_le_right _ _))
    dsimp [J,η]
    linarith only [h]
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hσg : σ ≤ g/2 := min_le_left _ _
  have hσr : σ ≤ r/4 := min_le_right _ _
  obtain ⟨c,hc,hNorm⟩ := exists_ginibreScaledWishartDensityConstant_le hk
    (show 0 < g/4 by positivity)
  let F := (2*a)^(k*k-1)*((1/2:ℝ)^k)⁻¹^k*(C*(2+2*a+b)^p)*((k*k:ℕ):ℝ)*b
  let T := C*(1+b+η)^p * (Real.exp (4*h*(p:ℝ)))^(1/2:ℝ) * (4*h^2)^(1/2:ℝ)
  let D := c.toReal*F+2*T+1
  have hF : 0 ≤ F := by positivity
  have hT : 0 ≤ T := by positivity
  have hD : 0 < D := by positivity
  refine ⟨b/2,by positivity,σ,hσ,D,hD,?_⟩
  intro n hp P hP hGrow q hq hq₁ E hE
  let w : ℝ := ((k+n:ℕ):ℝ)
  let N := (ginibreScaledWishartDensityConstant w k n).toReal
  let K := ((1/2:ℝ)^k)⁻¹^k*Real.exp (w*(J-h-g))*(C*(2+2*a+b)^p)
  have hw : 0 ≤ w := by positivity
  have hCone : h*(2*a) < 1-q := by
    have h := sub_pos.mpr hqMax
    linarith only [ha₀,h,hq₁]
  have hTail : 4*ε+η ≤ a := by dsimp [ε]; linarith only [hη₀,ha.le]
  have hNear : h*(2*a+η) ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hη₀ hh.le
    linarith only [ha₀,h,hqMax₀]
  have hFront : h^2*t+η < a := by linarith only [ht₀,hη₀,ha]
  have hNormal : N ≤ c.toReal*Real.exp (w*(h+g/4)) := by
    have hp : (c*ENNReal.ofReal (Real.exp (w*(h+g/4)))) ≠ ⊤ :=
      ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_mono hp (hNorm n)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have hFaceBound : N*((2*a)^(k*k-1)*(K+K)*((k*k:ℕ):ℝ)*(b/2)) ≤
      (c.toReal*F)*Real.exp (-σ*w) := by
    have hEq : (2*a)^(k*k-1)*(K+K)*((k*k:ℕ):ℝ)*(b/2) = F*Real.exp (w*(J-h-g)) := by
      unfold K F
      ring
    rw [hEq]
    calc
      _ ≤ (c.toReal*Real.exp (w*(h+g/4)))*(F*Real.exp (w*(J-h-g))) :=
        mul_le_mul_of_nonneg_right hNormal (by positivity)
      _ = (c.toReal*F)*Real.exp (w*(h+g/4)+w*(J-h-g)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        gcongr
        have h := mul_le_mul_of_nonneg_left (show J+g/4-g ≤ -σ by linarith) hw
        linarith only [h]
  have hTailBound : (ginibreRadialTruncationBound (k+n) k p C b ε).toReal ≤
      T*Real.exp (-σ*w) := by
    rw [ginibreRadialTruncationBound_toReal (k+n) k p hC hb.le]
    change T*Real.exp (w*(J-r/2)) ≤ _
    apply mul_le_mul_of_nonneg_left _ hT
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (show J-r/2 ≤ -σ by linarith) hw
    linarith only [h]
  have h := norm_ginibreNormalizedRadialTranslation_sub_le n hk P hP E p hp
    ha hb.le hq hCone hE hC hε hε₁ hTail ht ht₁ hNear hFront hGrow
  refine h.trans ?_
  change N*((2*a)^(k*k-1)*(K+K)*((k*k:ℕ):ℝ)*(b/2)) +
    2*(ginibreRadialTruncationBound (k+n) k p C b ε).toReal ≤ D*Real.exp (-σ*w)
  have hE₀ := Real.exp_nonneg (-σ*w)
  dsimp [D]
  linarith only [hFaceBound, hTailBound,hE₀]

end NHBandPoisson
