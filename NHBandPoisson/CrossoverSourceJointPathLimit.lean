module

public import NHBandPoisson.CrossoverSourcePositivePathLimit
public import NHBandPoisson.CrossoverSourceAngularPathLimit
public import NHBandPoisson.CrossoverPathFunctional

/-! The two microscopic source factors on the finite ring converge
together to the source exponent of the critical path functional. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem crossoverSourcePositiveTrace_ofReal_re (A F : M) (hF : F.IsHermitian) :
    ((Aᴴ * F * A * F⁻¹).trace.re : ℂ) = (Aᴴ * F * A * F⁻¹).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF.eq, hF.inv.eq]
  rw [Matrix.trace_mul_comm F⁻¹]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1200000 in
theorem tendsto_crossoverRingSourceWeight
    {l W : ℕ → ℕ} (d : Fin k → ℂ) (A : M)
    (F : ∀ j, Fin (l j + 1) → M) (R : ∀ j, Fin (l j + 1) → M)
    (Y : ∀ j, Fin (l j + 1) → U) (f : C(unitInterval, M)) (u : C(unitInterval, U))
    (hL : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hPos : ∀ s, (f s).PosDef)
    (hStepF : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖F j (finRotate (l j + 1) i) - F j i‖ ≤ η)
    (hGridF : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖F j i - f (crossoverGridEndpoint (l j) i.castSucc)‖ ≤ η)
    (hStepY : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖(Y j (finRotate (l j + 1) i)).val - (Y j i).val‖ ≤ η)
    (hRad : ∀ η > 0, ∀ᶠ j in atTop, ∀ i, ‖R j i - (1 : M)‖ ≤ η)
    (hGridY : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖(Y j i).val - (u (crossoverGridEndpoint (l j) i.castSucc)).val‖ ≤ η) :
    let N (j : ℕ) := (W j : ℝ) * ((l j + 1 : ℕ) : ℝ)
    Tendsto (fun j ↦ Complex.exp (-( (W j : ℝ) * ginibreSchurMassCost (F j)
        (((Real.sqrt (N j))⁻¹ : ℝ) • A) : ℝ)) *
      ∏ i, (ginibreRingOrdinaryRedistributedFactor
          (fun a ↦ ((Real.sqrt (N j))⁻¹ : ℂ) * d a) (R j) (Y j) i /
        ginibreRingOrdinaryRedistributedFactor (fun _ ↦ 0) (R j) (Y j) i) ^ (W j - k))
      atTop (𝓝 (Complex.exp (crossoverPathSourceExponent (Matrix.diagonal d) A
        (fun s ↦ f (projIcc 0 1 zero_le_one s)) (fun s ↦ u (projIcc 0 1 zero_le_one s))))) := by
  intro N
  let L (j : ℕ) := ((l j + 1 : ℕ) : ℝ)
  let w (j : ℕ) := (W j : ℝ)
  let n (j : ℕ) := W j - k
  let p : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hLpos (j : ℕ) : 0 < L j := by unfold L; positivity
  have hw : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hwPos : ∀ᶠ j in atTop, 0 < w j := hw.eventually_gt_atTop 0
  have hwPosNat : ∀ᶠ j in atTop, 0 < W j := hW.eventually_gt_atTop 0
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono _ hw
    intro j
    change w j ≤ w j * L j
    refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
    unfold L
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (l j))
  have hScale : Tendsto (fun j ↦ (n j : ℝ) * L j / N j) atTop (𝓝 1) := by
    have hInv : Tendsto (fun j ↦ (w j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hw
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hInv.const_mul (k : ℝ))
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [hwPos, hW.eventually_ge_atTop k] with j hj hK
    change 1 - (k : ℝ) * (w j)⁻¹ = (n j : ℝ) * L j / (w j * L j)
    have hCast : (n j : ℝ) = w j - (k : ℝ) := Nat.cast_sub hK
    rw [hCast]
    field_simp [(hLpos j).ne', hj.ne']
  have hDet (s : unitInterval) : IsUnit (f s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hPos s).isUnit
  let X (s : ℝ) := (Aᴴ * f (p s) * A * (f (p s))⁻¹).trace
  let D := Matrix.diagonal d
  let Z (s : ℝ) := ((u (p s)).valᴴ * D * (u (p s)).val * Dᴴ).trace
  let I := ∫ s : ℝ in (0 : ℝ)..1, (X s).re
  have hCost : Tendsto (fun j ↦ w j * ginibreSchurMassCost (F j)
      (((Real.sqrt (N j))⁻¹ : ℝ) • A)) atTop (𝓝 I) :=
    tendsto_crossoverRingSchurSourceCost A F f hL hwPosNat hDet hStepF hGridF
  have hExp : Tendsto (fun j ↦ Complex.exp (-(w j * ginibreSchurMassCost (F j)
      (((Real.sqrt (N j))⁻¹ : ℝ) • A) : ℝ))) atTop (𝓝 (Complex.exp (-(I : ℂ)))) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hCost.neg
    have h' := Complex.continuous_exp.continuousAt.tendsto.comp h
    rw [Complex.ofReal_neg] at h'
    apply h'.congr'
    filter_upwards with j
    exact congrArg Complex.exp (Complex.ofReal_neg _)
  have hAng := tendsto_crossoverRingOrdinaryAngularSource d Y R u hL hN
    hScale hStepY hRad hGridY
  have hAng' : Tendsto _ atTop (𝓝 (Complex.exp (∫ s : ℝ in (0 : ℝ)..1, Z s))) := hAng
  have h := hExp.mul hAng'
  rw [← Complex.exp_add] at h
  have hF : Continuous (fun s : ℝ ↦ f (p s)) := f.continuous.comp continuous_projIcc
  have hInvF : Continuous (fun s : ℝ ↦ (f (p s))⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hc : ContinuousAt (fun B : M ↦ B⁻¹) (f (p s)) := by
      apply continuousAt_matrix_inv
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (hDet _).ne_zero
    exact hc.comp (x := s) hF.continuousAt
  have hCX : Continuous X :=
    (((continuous_const.matrix_mul hF).matrix_mul continuous_const).matrix_mul hInvF).matrix_trace
  have hU : Continuous (fun s : ℝ ↦ (u (p s)).val) :=
    continuous_subtype_val.comp (u.continuous.comp continuous_projIcc)
  have hCZ : Continuous Z := (((hU.matrix_conjTranspose.matrix_mul
    continuous_const).matrix_mul hU).matrix_mul continuous_const).matrix_trace
  have hX : (I : ℂ) = ∫ s : ℝ in (0 : ℝ)..1, X s := by
    dsimp only [I]
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact crossoverSourcePositiveTrace_ofReal_re A (f (p s)) (hPos _).isHermitian
  have hExponents : -(I : ℂ) + (∫ s : ℝ in (0 : ℝ)..1, Z s) =
      crossoverPathSourceExponent D A (fun s ↦ f (p s)) (fun s ↦ u (p s)) := by
    rw [hX, neg_add_eq_sub]
    exact (intervalIntegral.integral_sub (hCZ.intervalIntegrable _ _)
      (hCX.intervalIntegrable _ _)).symm
  rw [hExponents] at h
  exact h

end NHBandPoisson
