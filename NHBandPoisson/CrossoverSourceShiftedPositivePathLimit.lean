module

public import NHBandPoisson.CrossoverSourcePositivePathLimit
public import NHBandPoisson.CrossoverSourceTraceZeroCross

/-! At a nonzero center the shifted positive source has the same limit
as the center quadratic source once the local-frame quadratic sum is
asymptotically scalar. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem norm_crossoverMatrix_entry_le_opNorm (X : M) (a b : Fin k) : ‖X a b‖ ≤ ‖X‖ := by
  let v : EuclideanSpace ℂ (Fin k) := PiLp.single 2 b 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin k) ℂ).symm (X *ᵥ ⇑v)) a).trans
    (X.l2_opNorm_mulVec v)
  rw [hv, mul_one] at h
  simpa [v, PiLp.ofLp_single, Matrix.mulVec_single_one] using h

theorem ginibreSchurMassCost_shifted_source {l : ℕ}
    (F : Fin (l + 1) → M) (hF : ∀ i, (F i).PosDef) (a : ℂ) (ε : ℝ) (A : M) :
    let S := frameMassThreePointAverage (finRotate (l + 1)) F
    ginibreSchurMassCost F (a • (1 : M) + (ε : ℂ) • A) -
        ‖a‖^2 * ginibreSchurMassCost F 1 =
      ginibreSchurMassCost F ((ε : ℂ) • A) +
        2 * ε * (a * ginibreSchurFramePairing F S A 1).re := by
  intro S
  have hCost (T : M) : ginibreSchurMassCost F T = ginibreSchurFrameCost F S T := by
    simp only [ginibreSchurMassCost, ginibreSchurFrameCost, ginibreSchurFramePairing, Complex.re_sum, S]
  have hPair : ginibreSchurFramePairing F S ((ε : ℂ) • A) 1 =
      (ε : ℂ) * ginibreSchurFramePairing F S A 1 := by
    simp only [ginibreSchurFramePairing, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  simp only [hCost]
  rw [ginibreSchurFrameCost_add_scalar F S _ a
      (fun i ↦ (hF i).isHermitian)
      (fun i ↦ (frameMassThreePointAverage_posDef _ _ hF i).isHermitian), hPair]
  rw [← mul_assoc a, mul_comm a, mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

set_option maxHeartbeats 1700000 in
theorem tendsto_crossoverRingShiftedPositiveSourceCost
    {l W : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ) (A : M) (hA : A.trace = 0)
    (a : ℕ → ℂ) {a₀ : ℂ} (ha : Tendsto a atTop (𝓝 a₀))
    (F : ∀ j, Fin (l j + 1) → M) (f : C(unitInterval, M))
    (hL : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun j ↦ ((l j + 1 : ℕ) : ℝ) / (W j : ℝ)) atTop (𝓝 τ))
    (hF : ∀ j i, (F j i).PosDef) (hf : ∀ s, (f s).PosDef)
    (hGrid : ∀ η > 0, ∀ᶠ j in atTop, ∀ (i : Fin (l j + 1)) (b c : Fin k),
      ‖(F j i - f (crossoverGridEndpoint (l j) i.castSucc)) b c‖ ≤ η)
    (η : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j) (hη₀ : Tendsto η atTop (𝓝 0))
    (hStep : ∀ᶠ j in atTop, ∀ i, ‖crossoverRingFrameDifference (finRotate (l j + 1)) (F j) i‖ ≤ η j)
    {B K : ℝ} (hB : 0 ≤ B)
    (hInv : ∀ᶠ j in atTop, ∀ i, ‖(F j i)⁻¹‖ ≤ B ∧
      ‖(frameMassThreePointAverage (finRotate (l j + 1)) (F j) i)⁻¹‖ ≤ B)
    (hSquares : ∀ᶠ j in atTop,
      (∑ i, ‖crossoverRingFrameDifference (finRotate (l j + 1)) (F j) i‖^2) ≤ K)
    (c : ℕ → ℂ) (hScalar : Tendsto (fun j ↦
      ‖crossoverRingFrameCrossQuadratic (finRotate (l j + 1)) (F j) - c j • (1 : M)‖)
      atTop (𝓝 0)) :
    let ε (j : ℕ) := (Real.sqrt ((W j : ℝ) * ((l j + 1 : ℕ) : ℝ)))⁻¹
    Tendsto (fun j ↦ (W j : ℝ) *
      (ginibreSchurMassCost (F j) (a j • (1 : M) + (ε j : ℂ) • A) -
        ‖a j‖^2 * ginibreSchurMassCost (F j) 1))
      atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1, (Aᴴ * f (projIcc 0 1 zero_le_one s) *
        A * (f (projIcc 0 1 zero_le_one s))⁻¹).trace.re)) := by
  intro ε
  let S (j : ℕ) := frameMassThreePointAverage (finRotate (l j + 1)) (F j)
  let C (j : ℕ) := ginibreSchurFramePairing (F j) (S j) A 1
  let L (j : ℕ) := ((l j + 1 : ℕ) : ℝ)
  let w (j : ℕ) := (W j : ℝ)
  let Q (j : ℕ) := crossoverRingFrameCrossQuadratic (finRotate (l j + 1)) (F j)
  have hWpos := hW.eventually_gt_atTop 0
  have hLP (j : ℕ) : 0 < L j := by unfold L; positivity
  have hFdet (j : ℕ) (i : Fin (l j + 1)) : IsUnit (F j i).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hF j i).isUnit
  have hSdet (j : ℕ) (i : Fin (l j + 1)) : IsUnit (S j i).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (frameMassThreePointAverage_posDef _ _ (hF j) i).isUnit
  have hCN : Tendsto (fun j ↦ ‖C j‖) atTop (𝓝 0) := by
    have hMajor : Tendsto (fun j ↦
      ((k : ℝ) * ‖A‖ * (B^3 * K)) * η j + ((k : ℝ) * ‖A‖ / 9) * ‖Q j - c j • (1 : M)‖)
      atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (hη₀.const_mul ((k : ℝ) * ‖A‖ * (B^3 * K))).add (hScalar.const_mul ((k : ℝ) * ‖A‖ / 9))
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hMajor
    filter_upwards [hStep, hInv, hSquares] with j hj hI hKj
    have h := norm_ginibreSchurFramePairing_traceZero_le (finRotate (l j + 1)) (F j)
      A hA (c j) hB (hη j) (hFdet j) (fun i ↦ (hI i).1) hj (hSdet j) (fun i ↦ (hI i).2)
    refine h.trans ?_
    calc
      _ ≤ (k : ℝ) * ‖A‖ * (B^3 * η j * K) + (k : ℝ) * ‖A‖ * (‖Q j - c j • (1 : M)‖ / 9) := by
        gcongr
        exact mul_nonneg (pow_nonneg hB _) (hη j)
      _ = _ := by ring
  have hC : Tendsto C atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hCN
  have hCross : Tendsto (fun j ↦ (a j * C j).re) atTop (𝓝 0) := by
    have h := ha.mul hC
    rw [mul_zero] at h
    have h' := (Complex.continuous_re.continuousAt (x := 0)).tendsto.comp h
    rw [Complex.zero_re] at h'
    exact h'
  have hRatioInv : Tendsto (fun j ↦ w j / L j) atTop (𝓝 τ⁻¹) := by
    simpa only [inv_div] using hRatio.inv₀ hτ.ne'
  have hScale : Tendsto (fun j ↦ 2 * w j * ε j) atTop (𝓝 (2 * Real.sqrt τ⁻¹)) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hRatioInv).const_mul (2 : ℝ)
    apply h.congr'
    filter_upwards [hWpos] with j hj
    have hw : 0 < w j := by unfold w; exact_mod_cast hj
    change 2 * Real.sqrt (w j / L j) = 2 * w j * (Real.sqrt (w j * L j))⁻¹
    rw [Real.sqrt_div hw.le, Real.sqrt_mul hw.le]
    have hWs := Real.sq_sqrt hw.le
    field_simp [(Real.sqrt_pos.mpr hw).ne', (Real.sqrt_pos.mpr (hLP j)).ne']
    nlinarith only [hWs]
  have hMain := tendsto_crossoverRingSchurSourceCost A F f hL hWpos
    (fun s ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hf s).isUnit) (by
      intro t ht
      filter_upwards [hStep, hη₀.eventually_le_const ht] with j hj hh
      intro i
      apply (Matrix.norm_le_iff ht.le).mpr
      intro b c
      exact (norm_crossoverMatrix_entry_le_opNorm _ _ _).trans ((hj i).trans hh))
    (by
      intro t ht
      filter_upwards [hGrid t ht] with j hh
      exact fun i ↦ (Matrix.norm_le_iff ht.le).mpr (hh i))
  have h := hMain.add (hScale.mul hCross)
  rw [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards with j
  have hEq := ginibreSchurMassCost_shifted_source (F j) (hF j) (a j) (ε j) A
  change w j * ginibreSchurMassCost (F j) ((ε j : ℂ) • A) +
      (2 * w j * ε j) * (a j * C j).re =
    w j * (ginibreSchurMassCost (F j) (a j • (1 : M) + (ε j : ℂ) • A) -
      ‖a j‖^2 * ginibreSchurMassCost (F j) 1)
  rw [hEq]
  change _ + _ = w j * (_ + 2 * ε j * (a j * C j).re)
  ring

end NHBandPoisson
