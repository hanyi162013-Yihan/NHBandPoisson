module

public import NHBandPoisson.GinibreComplexRadialExpectation
public import NHBandPoisson.GinibreRadialBoxTranslation

/-! All mass omitted by the radial box is controlled by the one-site Wishart norm tail. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

def ginibreRadialTruncationBound (W k p : ℕ) (C b ε : ℝ) : ℝ≥0∞ :=
  let η := (k:ℝ)^3*b
  ENNReal.ofReal (Real.exp ((W:ℝ)*(k:ℝ)*(b+η))) * ENNReal.ofReal (C*(1+b+η)^p) *
    (ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ)))^(1/2:ℝ) *
      ENNReal.ofReal (4*(k:ℝ)^2 * Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ)))^(1/2:ℝ))

private theorem ginibreRadialTruncationBound_ne_top (W k p : ℕ) (C b ε : ℝ) :
    ginibreRadialTruncationBound W k p C b ε ≠ ⊤ := by
  unfold ginibreRadialTruncationBound
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ?_ ?_) <;> exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

theorem norm_ginibreRadialConeIntegral_sub_box_le (n : ℕ) (hk : 0 < k)
    (P : M → ℂ) (hP : Continuous P) (E : M) (p : ℕ) (hp : 4*p ≤ k+n)
    {a b q ε C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hCone : (k:ℝ)*(2*a) < 1-q) (hE : ‖E‖ ≤ b) (hC : 0 ≤ C)
    (hε : 0 < ε) (hε' : ε < 1) (hFar : 4*ε+(k:ℝ)^3*b ≤ a)
    (hGrow : ∀ A : M, ‖P A‖ ≤ C*(1+‖A‖)^p) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    (ginibreScaledWishartDensityConstant w k n).toReal *
      ‖(∫ x in ginibreRadialCone k q, ginibreComplexRadialWeight w n P
          (hermitianMatrixOfCoordinates x+E))-
        ∫ x in ginibreRadialBox k a, ginibreComplexRadialWeight w n P
          (hermitianMatrixOfCoordinates x+E)‖ ≤
      (ginibreRadialTruncationBound (k+n) k p C b ε).toReal := by
  intro w
  let η := (k:ℝ)^3*b
  let c := C*(1+b+η)^p
  let N := ginibreScaledWishartDensityConstant w k n
  let A (x : H) := hermitianMatrixOfCoordinates x
  let f (x : H) := ginibreComplexRadialWeight w n P (A x+E)
  let B := ginibreRadialBox k a
  let D := ginibreRadialCone k q
  let J := ginibreRadialTruncationBound (k+n) k p C b ε
  have hw : 0 < w := Nat.cast_pos.mpr (by omega)
  have hη : 0 ≤ η := by positivity
  have hN₀ := ginibreScaledWishartDensityConstant_ne_zero w hw k n
  have hB : MeasurableSet B := measurableSet_ginibreRadialBox k a
  have hD : MeasurableSet D := measurableSet_ginibreRadialCone k q
  have hBsub : B ⊆ D := fun x hx ↦ posDef_sub_scalar_of_mem_ginibreRadialBox ha hCone x hx
  have hDpos (x : H) (hx : x ∈ D) : (A x).PosDef := by
    have h := (show (A x-q • (1:M)).PosDef from hx).add_posSemidef
      (Matrix.PosSemidef.one.smul hq)
    rwa [sub_add_cancel] at h
  have hOne : ‖(1:M)‖ ≤ 1 := by
    let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    exact (norm_one (α := M)).le
  have hShift : ‖η • (1:M)‖ ≤ η := by
    rw [norm_smul,Real.norm_of_nonneg hη]
    exact mul_le_of_le_one_right hη hOne
  have hTest (x : H) : ‖P (A x+E)‖ ≤ c*(1+‖A x+η • (1:M)‖)^p := by
    have h1 : ‖A x+E‖ ≤ ‖A x+η • (1:M)‖ + (b+η) := by
      rw [show A x+E = (A x+η • (1:M))+(E-η • (1:M)) by abel]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add hE hShift)))
    have h2 : 1+‖A x+E‖ ≤ (1+b+η)*(1+‖A x+η • (1:M)‖) := by
      nlinarith only [h1,mul_nonneg (add_nonneg hb hη) (norm_nonneg (A x+η • (1:M)))]
    refine (hGrow (A x+E)).trans ?_
    unfold c
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 p) hC
  have hOut (x : H) (hx : x ∈ D \ B) : 4*ε ≤ ‖A x+η • (1:M)-(1:M)‖ := by
    have h1 := norm_sub_one_ge_of_notMem_ginibreRadialBox x hx.2
    change a ≤ ‖A x-(1:M)‖ at h1
    rw [show A x-(1:M)=(A x+η • (1:M)-(1:M))-η • (1:M) by abel] at h1
    have h2 := h1.trans ((norm_sub_le _ _).trans (add_le_add le_rfl hShift))
    change 4*ε+η ≤ a at hFar
    linarith
  have hBound : N*(∫⁻ x in D \ B, ENNReal.ofReal ‖f x‖) ≤ J :=
    lintegral_ginibreComplexRadialWeight_outside_le n hk P E hb hE
      (show 0 ≤ c by positivity) hε hε' p hp (hD.diff hB) (fun x hx ↦ hDpos x hx.1)
      hOut (fun x _ ↦ hTest x)
  have hf : Continuous f :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (((continuous_hermitianMatrixOfCoordinates k).add continuous_const).matrix_trace))).mul
      ((((continuous_hermitianMatrixOfCoordinates k).add continuous_const).matrix_det).pow n) |>.mul
        (hP.comp ((continuous_hermitianMatrixOfCoordinates k).add continuous_const))
  have hAll : IntegrableOn f D := by
    refine ⟨hf.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
    let g (R : M) := ENNReal.ofReal c * ENNReal.ofReal ((1+‖R‖)^p)
    have hg' : Continuous (fun R : M ↦ (1+‖R‖)^p) := (continuous_const.add continuous_norm).pow p
    have hg : Measurable g := measurable_const.mul hg'.measurable.ennreal_ofReal
    have hDom := lintegral_ginibreComplexRadialWeight_shift_le w hw n P E hb hE hD hDpos hg
      (fun x _ ↦ by rw [show g _ = ENNReal.ofReal (c*(1+‖A x+η • (1:M)‖)^p) from
          (ENNReal.ofReal_mul (by positivity : 0 ≤ c)).symm]; exact ENNReal.ofReal_le_ofReal (hTest x))
    have hG : (∫⁻ R, g R ∂ginibreScaledWishartLaw w (k+n) k) < ⊤ := by
      unfold g
      rw [lintegral_const_mul _ hg'.measurable.ennreal_ofReal]
      exact (mul_le_mul_right (lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le hk
        (r:=k+n) (by omega) p (by omega)) _).trans_lt
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top
    have h := hDom.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne).lt_top
    by_contra! hInf
    have ht : (∫⁻ x in D, ENNReal.ofReal ‖f x‖) = ⊤ := top_le_iff.mp hInf
    change N*(∫⁻ x in D, ENNReal.ofReal ‖f x‖) < ⊤ at h
    change N ≠ 0 at hN₀
    rw [ht,ENNReal.mul_top hN₀] at h
    exact (lt_irrefl (⊤ : ℝ≥0∞)) h
  rw [← setIntegral_sdiff hB hAll hBsub]
  calc
    _ ≤ N.toReal*(∫⁻ x in D \ B, ENNReal.ofReal ‖f x‖).toReal :=
      mul_le_mul_of_nonneg_left (norm_integral_le_lintegral_norm f) ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ginibreRadialTruncationBound_ne_top _ _ _ _ _ _) hBound

end NHBandPoisson
