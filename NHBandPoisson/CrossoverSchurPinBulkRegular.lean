module

public import NHBandPoisson.CrossoverSchurPinBulkCoercivity
public import NHBandPoisson.CrossoverSourcePositiveActualShift
public import NHBandPoisson.CrossoverPositiveFrameActionLimit

/-! A fixed fraction of the unshifted Gaussian cost remains available
on the regular chart for every translated trace-free source. Its
exponential quartic loss has bounded moments under the true frame law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 5700000 in
theorem exists_crossoverSourcePositiveShiftedExponent_gaussian_reserve (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {l : ℕ} {W : ℝ}, 0 < W → ∀ (a : ℂ), ‖a‖ ≤ 1 → ∀ (T : M[k+1]), T.trace=0 →
      ∀ (u : U[k+1,l]), (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i) ≤ 1/160) →
      crossoverSourcePositiveShiftedExponent W a T u ≤ -(crossoverSourcePositiveFiniteCost W T u)/2 + C*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u) := by
  obtain ⟨B,hB,hBound⟩ := exists_abs_ginibreRingPhysicalSchurMixedError_le k
  refine ⟨B^2/2,by positivity,?_⟩
  intro l W hW a ha T hT u hu
  let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  let P := crossoverSourcePositiveFiniteCost W T u
  let D := W*ginibreRingPhysicalSchurMixedError a u ((e:ℂ) • T)
  let Q := W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
  have hP : 0 ≤ P := crossoverSourcePositiveFiniteCost_nonneg hW.le T u
  have hQ : 0 ≤ Q := mul_nonneg hW.le (ginibreFrameFieldQuartic_nonneg _)
  have hD : |D| ≤ B*Real.sqrt P*Real.sqrt Q := by
    have hm := mul_le_mul_of_nonneg_left (hBound u a ((e:ℂ) • T) ha hu) hW.le
    unfold D
    rw [abs_mul,abs_of_nonneg hW.le]
    refine hm.trans_eq ?_
    let P₀ := ginibreRingPhysicalSchurCost u ((e:ℂ) • T)
    let Q₀ := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
    change W*(B*Real.sqrt P₀*Real.sqrt Q₀) = B*Real.sqrt (W*P₀)*Real.sqrt (W*Q₀)
    rw [Real.sqrt_mul hW.le P₀,Real.sqrt_mul hW.le Q₀]
    have hh := Real.sq_sqrt hW.le
    conv_lhs => rw [← hh]
    ring
  have hY : B*Real.sqrt P*Real.sqrt Q ≤ P/2 + B^2/2*Q := by
    have h := sq_nonneg (Real.sqrt P - B*Real.sqrt Q)
    rw [sub_sq,mul_pow,Real.sq_sqrt hP,Real.sq_sqrt hQ] at h
    nlinarith only [h]
  rw [crossoverSourcePositiveShiftedExponent_eq W a T hT]
  change -P-D ≤ -P/2+B^2/2*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
  rw [mul_assoc]
  exact (show -P-D ≤ -P+|D| by linarith only [neg_le_abs D]).trans
    (by linarith only [hD.trans hY])

theorem exists_eventually_trueFrame_clipped_quartic_moment (k : ℕ)
    (q : ℕ → ℝ) {q₀ δ τ A : ℝ} (hq₀ : 0 ≤ q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) (hA : 0≤A) :
    ∃ r > (0:ℝ), ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ η > 0, η≤r → ∀ᶠ n in atTop,
      (∫⁻ x in ginibreFrameClippingBox η, ENNReal.ofReal (Real.exp
        (A*(W n:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
        ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)) ≤ C := by
  let H := τ+1
  obtain ⟨r,B,hr,hB,hQ⟩ := exists_lintegral_crossoverSourcePositive_quadraticQuartic_le
    (H:=H) hδ hδ' (show 0≤2*A by positivity) k
  obtain ⟨s,D,hs,hD,hR⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le (H:=H) hδ hδ' k 2
  obtain ⟨m,hm,hM⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀ hδ hδ' hq hBulk hQL
    l W hL hW hWide hτ hRatio
  let c := (ENNReal.ofReal (m/2))⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (half_pos hm)).ne'
  refine ⟨min r s,lt_min hr hs,c*(ENNReal.ofReal D+ENNReal.ofReal B),
    ENNReal.mul_ne_top hc (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩),?_⟩
  intro η hη hmin
  filter_upwards [hM.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff hm).mpr (half_lt_self hm)),
    hL.eventually_ge_atTop 2,hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)] with n hmass hn hRat
  let Q (x : U[k+1,l n]) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let R := ginibreFrameExactClosedRemainder (k:=k) (n:=l n) (q n)
  let ν := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
  let w := (W n:ℝ)
  have hw : 0<w := by dsimp only [w]; exact_mod_cast hW n
  have hRm : Measurable R := measurable_ginibreFrameExactClosedRemainder _
  have hQm : Measurable Q := measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField
  have he (x : U[k+1,l n]) : ENNReal.ofReal (Real.exp (-w*R x))*ENNReal.ofReal (Real.exp (A*w*Q x)) ≤
      ENNReal.ofReal (Real.exp (-2*w*R x)) + ENNReal.ofReal (Real.exp ((2*A)*w*Q x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    by_cases h : -w*R x≤A*w*Q x
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h]))).trans (le_add_of_nonneg_left zero_le)
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [le_of_not_ge h]))).trans (le_add_of_nonneg_right zero_le)
  rw [ginibreFrameNormalizedTrueTangentMeasure,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  refine mul_le_mul' (ENNReal.inv_le_inv.mpr hmass) ?_
  rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,restrict_withDensity (measurableSet_ginibreFrameClippingBox η),
    lintegral_withDensity_eq_lintegral_mul _ ((hRm.const_mul (-w)).exp.ennreal_ofReal) ((hQm.const_mul (A*w)).exp.ennreal_ofReal)]
  refine (lintegral_mono he).trans ?_
  rw [lintegral_add_left (((hRm.const_mul (-2*w)).exp).ennreal_ofReal)]
  exact add_le_add (hR (by omega) (hq n) (hBulk n) hw hη (hmin.trans (min_le_right _ _)) hRat)
    (hQ (hq n) (hBulk n) hw hRat hη (hmin.trans (min_le_left _ _)))

end NHBandPoisson
