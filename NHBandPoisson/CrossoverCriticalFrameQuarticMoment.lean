module

public import NHBandPoisson.CrossoverSourcePositiveQuarticMoment
public import NHBandPoisson.GinibreFrameTrueTransferTail

/-! A lower bound for the true normalizer transfers the quadratic
quartic moments to the physical positive frame. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "U[" k "," n "]" => (GinibreHermitianComponent k → RingIncrements (n+1))

theorem exists_lintegral_trueFrame_clipped_quartic_le_of_ratio_le
    (k : ℕ) {δ D A : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hA : 0≤A) {m : ℝ≥0∞} (hm : m≠0) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ {n W : ℕ}, 3≤n+1 → 0<W →
      ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤D →
      m≤ginibreFrameTrueTangentMeasure k n W q Set.univ →
      (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
        ENNReal.ofReal (Real.exp (A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
        ∂ginibreFrameNormalizedTrueTangentMeasure k n W q) ≤ C := by
  obtain ⟨r,B,hr,hB,hQ⟩ := exists_lintegral_crossoverSourcePositive_quadraticQuartic_le
    (H:=D) hδ hδ' (show 0≤2*A by positivity) k
  obtain ⟨s,E,hs,hE,hR⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le (H:=D) hδ hδ' k 2
  refine ⟨min r s,lt_min hr hs,m⁻¹*(ENNReal.ofReal E+ENNReal.ofReal B),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩),?_⟩
  intro n W hL hW q ε hq hBulk hε hmin hRat hmass
  let Q (x : U[k+1,n]) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let R := ginibreFrameExactClosedRemainder (k:=k) (n:=n) q
  let ν := ginibreFrameQuadraticTangentMeasure k n q W
  let w := (W:ℝ)
  have hw : 0<w := by dsimp only [w]; exact_mod_cast hW
  have hQm : Measurable Q := measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField
  have he (x : U[k+1,n]) : ENNReal.ofReal (Real.exp (-w*R x))*ENNReal.ofReal (Real.exp (A*w*Q x)) ≤
      ENNReal.ofReal (Real.exp (-2*w*R x)) + ENNReal.ofReal (Real.exp ((2*A)*w*Q x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    by_cases h : -w*R x≤A*w*Q x
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h]))).trans (le_add_of_nonneg_left zero_le)
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [le_of_not_ge h]))).trans (le_add_of_nonneg_right zero_le)
  have hf : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (A*w*Q x))) :=
    ((hQm.const_mul (A*w)).exp).ennreal_ofReal
  rw [setLIntegral_ginibreFrameNormalizedTrue_eq_quadratic W q (measurableSet_ginibreFrameClippingBox ε) hf]
  refine mul_le_mul' (ENNReal.inv_le_inv.mpr hmass) ?_
  simp_rw [ginibreFrameRemainderDensity_eq_exp]
  refine (lintegral_mono he).trans ?_
  rw [lintegral_add_right _ ((hQm.const_mul ((2*A)*w)).exp.ennreal_ofReal)]
  exact add_le_add (hR hL hq hBulk hw hε (hmin.trans (min_le_right _ _)) hRat)
    (hQ hq hBulk hw hRat hε (hmin.trans (min_le_left _ _)))

end NHBandPoisson
