module

public import NHBandPoisson.CrossoverSourceAngularCrossExpansion
public import NHBandPoisson.CrossoverSourceAngularQuadraticPathLimit

/-! At a nonzero center the angular source in the translated radial
prefactor has the center orbital limit under the trace-zero quadratic
averaging rule. -/

@[expose] public noncomputable section

open Matrix Filter Set MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem sum_trace_ginibreMicroscopicLinearSource_eq_trace_averages {J : Type*} [Fintype J]
    (a : ℂ) (D : M) (hD : D.trace = 0) (Y : J → U) (Q : J → M) (c : ℂ) :
    (∑ i, (ginibreMicroscopicLinearSource a D (Y i) * Q i).trace) =
      star a * (D * ((∑ i, (Y i).val * Q i * (Y i).valᴴ) - c • (1 : M))).trace +
      a * (Dᴴ * ((∑ i, Q i) - c • (1 : M))).trace := by
  have hLin (i : J) : (ginibreConjugatedSource D (Y i) * Q i).trace =
      (D * ((Y i).val * Q i * (Y i).valᴴ)).trace := by
    unfold ginibreConjugatedSource
    rw [Matrix.mul_assoc (Y i).valᴴ, Matrix.mul_assoc (Y i).valᴴ, Matrix.trace_mul_comm (Y i).valᴴ]
    simp only [Matrix.mul_assoc]
  unfold ginibreMicroscopicLinearSource
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Finset.sum_add_distrib, hLin, ← Finset.mul_sum]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    hD, Matrix.trace_conjTranspose, star_zero, smul_zero, sub_zero, Matrix.mul_sum, Matrix.trace_sum]

set_option maxHeartbeats 2600000 in
theorem tendsto_crossoverRingShiftedAngularSourceWeight
    {l W : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ) (hk : 0 < k)
    (d : Fin k → ℂ) (hD : (Matrix.diagonal d).trace = 0)
    (a : ℕ → ℂ) {a₀ : ℂ} (ha : Tendsto a atTop (𝓝 a₀))
    (Y : ∀ j, Fin (l j + 1) → U) (y : ∀ j, Fin (l j + 1) → M) (u : C(unitInterval, U))
    (hL : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun j ↦ ((l j + 1 : ℕ) : ℝ) / (W j : ℝ)) atTop (𝓝 τ))
    (hYh : ∀ j i, (y j i).IsHermitian)
    (hY : ∀ j i, Y j (finRotate (l j + 1) i) = Y j i * ginibreHermitianExponential (y j i) (hYh j i))
    (hGrid : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖(Y j i).val - (u (crossoverGridEndpoint (l j) i.castSucc)).val‖ ≤ η)
    (r : ∀ j, Fin (l j + 1) → ℝ) (hr : ∀ j i, 0 ≤ r j i)
    (hSize : ∀ j i, ginibreMatrixOperatorNorm (y j ((finRotate (l j + 1)).symm i)) ≤ r j i ∧
      ginibreMatrixOperatorNorm (y j i) ≤ r j i)
    (hCube : Tendsto (fun j ↦ ∑ i, (r j i)^3) atTop (𝓝 0))
    (c : ℕ → ℂ)
    (hQuad : Tendsto (fun j ↦ ‖(∑ i, crossoverSourceAngularInverseQuadratic
      (y j ((finRotate (l j + 1)).symm i)) (y j i)) - c j • (1 : M)‖) atTop (𝓝 0))
    (hQuadConj : Tendsto (fun j ↦ ‖(∑ i, (Y j i).val * crossoverSourceAngularInverseQuadratic
      (y j ((finRotate (l j + 1)).symm i)) (y j i) * (Y j i).valᴴ) - c j • (1 : M)‖)
      atTop (𝓝 0)) :
    let ε (j : ℕ) := (Real.sqrt ((W j : ℝ) * ((l j + 1 : ℕ) : ℝ)))⁻¹
    Tendsto (fun j ↦ Complex.exp ((W j : ℂ) * ∑ i,
      ((ginibreRingRadialShift (fun p ↦ a j + (ε j : ℂ) * d p) (Y j) i).trace -
        (ginibreRingRadialShift (fun _ ↦ a j) (Y j) i).trace))) atTop
      (𝓝 (Complex.exp (∫ s : ℝ in (0 : ℝ)..1,
        ((u (projIcc 0 1 zero_le_one s)).valᴴ * Matrix.diagonal d *
          (u (projIcc 0 1 zero_le_one s)).val * (Matrix.diagonal d)ᴴ).trace))) := by
  intro ε
  let D := Matrix.diagonal d
  let L (j : ℕ) := ((l j + 1 : ℕ) : ℝ)
  let w (j : ℕ) := (W j : ℝ)
  let Q (j : ℕ) (i : Fin (l j + 1)) :=
    crossoverSourceAngularInverseQuadratic (y j ((finRotate (l j + 1)).symm i)) (y j i)
  let T (j : ℕ) := ∑ i, (ginibreMicroscopicLinearSource (a j) D (Y j i) * Q j i).trace
  let G (j : ℕ) (i : Fin (l j + 1)) := (ginibreRingRadialAngularFactor (Y j) i)⁻¹
  let O (j : ℕ) := ∑ i, (ginibreConjugatedSource D (Y j i) * G j i * Dᴴ).trace
  let E (j : ℕ) := (W j : ℂ) * ∑ i,
    ((ginibreRingRadialShift (fun p ↦ a j + (ε j : ℂ) * d p) (Y j) i).trace -
      (ginibreRingRadialShift (fun _ ↦ a j) (Y j) i).trace)
  let A (j : ℕ) := ((w j * ε j : ℝ) : ℂ) * T j + ((w j * (ε j)^2 : ℝ) : ℂ) * O j
  have hLpos (j : ℕ) : 0 < L j := by unfold L; positivity
  have hRadii (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ i, r j i ≤ η := by
    filter_upwards [hCube.eventually_le_const (show 0 < η^3 by positivity)] with j hj
    intro i
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hη.le
    exact (Finset.single_le_sum (fun i _ ↦ pow_nonneg (hr j i) _) (Finset.mem_univ i)).trans hj
  have hG (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ i, ‖G j i - (1 : M)‖ ≤ η := by
    obtain ⟨δ, K, hδ, hK, hNear⟩ := exists_norm_ginibreAngularInverse_sub_linear_le hk
    let s := min δ (η / K)
    have hs : 0 < s := lt_min hδ (div_pos hη hK)
    filter_upwards [hL.eventually_ge_atTop 2, hRadii s hs] with j hj hs'
    intro i
    have hEq := ginibreRingRadialAngularFactor_eq_exponentialDeviation (by omega : 3 ≤ l j + 1)
      (Y j) (y j) (hYh j) (hY j) i
    have h := (hNear _ _ (r j i) (hr j i) ((hs' i).trans (min_le_left _ _))
      (hSize j i).1 (hSize j i).2).2.2
    have hInv : ‖G j i - (1 : M)‖ ≤ K * r j i := by simpa only [G, hEq] using h
    exact hInv.trans (by rw [mul_comm]; exact (le_div_iff₀ hK).mp ((hs' i).trans (min_le_right _ _)))
  have hO := tendsto_crossoverRingAngularQuadraticAverage hL D Y u hGrid hG
  have hON : Tendsto (fun j ↦ ((w j * (ε j)^2 : ℝ) : ℂ) * O j) atTop
      (𝓝 (∫ s : ℝ in (0 : ℝ)..1, ((u (projIcc 0 1 zero_le_one s)).valᴴ * D *
        (u (projIcc 0 1 zero_le_one s)).val * Dᴴ).trace)) := by
    apply hO.congr'
    filter_upwards [hW.eventually_gt_atTop 0] with j hj
    have hw : 0 < w j := by unfold w; exact_mod_cast hj
    have hMul : w j * (ε j)^2 = (L j)⁻¹ := by
      change w j * ((Real.sqrt (w j * L j))⁻¹)^2 = (L j)⁻¹
      rw [inv_pow, Real.sq_sqrt (mul_nonneg hw.le (hLpos j).le)]
      field_simp [hw.ne', (hLpos j).ne']
    change O j / ((L j : ℝ) : ℂ) = ((w j * (ε j)^2 : ℝ) : ℂ) * O j
    rw [hMul, Complex.ofReal_inv, div_eq_inv_mul]
  have hT : Tendsto T atTop (𝓝 0) := by
    let U₁ (j : ℕ) := (∑ i, (Y j i).val * Q j i * (Y j i).valᴴ) - c j • (1 : M)
    let U₂ (j : ℕ) := (∑ i, Q j i) - c j • (1 : M)
    have hU₁ : Tendsto U₁ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hQuadConj
    have hU₂ : Tendsto U₂ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hQuad
    have hRead (F : M) : Continuous (fun X : M ↦ (F * X).trace) :=
      (continuous_const.matrix_mul continuous_id).matrix_trace
    have h₁ := (hRead D).continuousAt.tendsto.comp hU₁
    have h₂ := (hRead Dᴴ).continuousAt.tendsto.comp hU₂
    have h := (continuous_star.continuousAt.tendsto.comp ha).mul h₁ |>.add (ha.mul h₂)
    simp only [Matrix.trace_zero, mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards with j
    exact (sum_trace_ginibreMicroscopicLinearSource_eq_trace_averages (a j) D hD (Y j) (Q j) (c j)).symm
  have hScale : Tendsto (fun j ↦ w j * ε j) atTop (𝓝 (Real.sqrt τ⁻¹)) := by
    have hInv : Tendsto (fun j ↦ w j / L j) atTop (𝓝 τ⁻¹) := by
      simpa only [inv_div] using hRatio.inv₀ hτ.ne'
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp hInv).congr'
    filter_upwards [hW.eventually_gt_atTop 0] with j hj
    have hw : 0 < w j := by unfold w; exact_mod_cast hj
    change Real.sqrt (w j / L j) = w j * (Real.sqrt (w j * L j))⁻¹
    rw [Real.sqrt_div hw.le, Real.sqrt_mul hw.le]
    have hWs := Real.sq_sqrt hw.le
    field_simp [(Real.sqrt_pos.mpr hw).ne', (Real.sqrt_pos.mpr (hLpos j)).ne']
    nlinarith only [hWs]
  have hSC : Tendsto (fun j ↦ ((w j * ε j : ℝ) : ℂ)) atTop (𝓝 ((Real.sqrt τ⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hScale
  have hA := (hSC.mul hT).add hON
  simp only [mul_zero, zero_add] at hA
  have hA' : Tendsto A atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1,
      ((u (projIcc 0 1 zero_le_one s)).valᴴ * D *
        (u (projIcc 0 1 zero_le_one s)).val * Dᴴ).trace)) := hA
  obtain ⟨δ, hδ, K, hK, hTaylor⟩ := exists_norm_crossoverSource_angularTrace_sub_quadratic_le hk
  have hBound : ∀ᶠ j in atTop,
      ‖E j - A j‖ ≤ ((K * ‖a j‖ * ‖D‖) * (w j * ε j)) * ∑ i, (r j i)^3 := by
    filter_upwards [hL.eventually_ge_atTop 2, hRadii δ hδ] with j hj hSmall
    have h := hTaylor (by omega : 3 ≤ l j + 1) (a j) (ε j) d hD (Y j) (y j)
      (hYh j) (hY j) (r j) (fun i ↦ ⟨hr j i, hSmall i⟩) (hSize j)
    have hε : 0 ≤ ε j := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hEq : E j - A j = (W j : ℂ) *
      ((∑ i, ((ginibreRingRadialShift (fun p ↦ a j + (ε j : ℂ) * d p) (Y j) i).trace -
        (ginibreRingRadialShift (fun _ ↦ a j) (Y j) i).trace)) - (ε j : ℂ) * T j - (ε j : ℂ)^2 * O j) := by
      simp only [E, A, w, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    rw [hEq, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (h.trans_eq (by rw [abs_of_nonneg hε])) (Nat.cast_nonneg _)).trans_eq (by
      unfold w
      ring)
  have hUpper : Tendsto (fun j ↦ ((K * ‖a j‖ * ‖D‖) * (w j * ε j)) * ∑ i, (r j i)^3) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((ha.norm.const_mul K).mul_const ‖D‖).mul hScale).mul hCube
  have hErrN : Tendsto (fun j ↦ ‖E j - A j‖) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hBound hUpper
  have hErr := (tendsto_zero_iff_norm_tendsto_zero.mpr hErrN).add hA'
  simp only [sub_add_cancel, zero_add] at hErr
  exact Complex.continuous_exp.continuousAt.tendsto.comp hErr

end NHBandPoisson
