module

public import NHBandPoisson.GibbsIncrementCubeExponentialMoment
public import NHBandPoisson.QuadraticRingIncrementExponentialMoment
public import NHBandPoisson.RingGibbsLocalizedLogRatioMoment
public import NHBandPoisson.LocalizedTiltMomentTotalVariation

/-! The localized coordinate moments give a total-variation bound
with log-ratio error proportional to ring length over square root of width. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 6500000 in
theorem exists_tvDist_pinnedRingGibbsProbabilityLaw_le_of_moments {δ L : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ {q W u d : ℝ} (_hq : 0 ≤ q) (_hBulk : q ≤ 1-δ)
      (_hW : 1 ≤ W) (_hgap : L < W/2) (_hu : 0 ≤ u) (_hd : 0 < d)
      (_hSmall : 2*(2*L/W+Real.sqrt (28*u/W)) ≤ 1/4)
      (k : ℕ) (_hk : 2 ≤ k+1) {H : RingIncrements (k+1) → ℝ} (_hH : Measurable H)
      (_hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
      (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞),
      let r := gibbsIncrementRadius δ W L u
      let e := 2*((k+1:ℕ):ℝ)*Real.exp (-u)+C*(((k+1:ℕ):ℝ)/Real.sqrt W)/d
      r ≤ 1 → Real.sqrt W*r^2 ≤ 1 → e < 1 →
        tvDist (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))
          (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1))) ≤
          2*(Real.exp (2*d)/(1-e)-1)+4*e := by
  obtain ⟨C₀,hC₀,hPExp⟩ := exists_lintegral_exp_abs_increment_restrictCube_le
  obtain ⟨C₁,hC₁,hRatio⟩ := exists_lintegral_abs_ringGibbsLogRatio_restrictCube_le
  let M₀ := 2*Real.exp ((9/δ)*(C₀+L)+7*(9/δ)^2)
  let M₁ := 2*Real.exp (1/(2*(2*δ/9)))
  let M := M₀+M₁
  have hM₀ : 0 < M₀ := by unfold M₀; positivity
  have hM₁ : 0 < M₁ := by unfold M₁; positivity
  have hM : 0 < M := add_pos hM₀ hM₁
  let C := (6*C₁+L)*M
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro q W u d hq hBulk hW hgap hu hd hSmall k hk H hH hLip hFin r e hr hScale he
  let A := incrementCube (k+1) r
  let α := ((k+1:ℕ):ℝ)/Real.sqrt W
  let T := 2*((k+1:ℕ):ℝ)*Real.exp (-u)
  let Q : Measure (RingIncrements (k+1)) := quadraticRingGaussianIncrementLaw q W k
  let P : Measure (RingIncrements (k+1)) := pinnedRingGibbsProbabilityLaw k q W H hFin
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hr₀ : 0 ≤ r := by unfold r gibbsIncrementRadius; positivity
  let _ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hTailQ : Q.real Aᶜ ≤ T := by
    have h := measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le hq hδ hδ' hBulk hWp hr₀ k
    have hExp := Real.exp_le_exp.mpr (neg_le_neg (score_radius_gaussian_tail_exponent_le hδ hδ' hWp hL hu))
    exact h.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  have hTailP : P.real Aᶜ ≤ T :=
    measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le hq hδ hδ' hBulk hWp hL hgap hu
      hSmall k hk hH hLip hFin
  have hMomQ (j : Fin (k+1)) :
      (∫⁻ y in A, ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|)) ∂Q) ≤ ENNReal.ofReal M := by
    have h := lintegral_exp_abs_quadraticRingGaussianIncrementLaw_le hq hδ hδ' hBulk hWp k j
    have hF : (∫⁻ y in A, ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|)) ∂Q) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|)) ∂Q := by
      simpa only [Measure.restrict_univ] using lintegral_mono_set
        (f:=fun y ↦ ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|))) (subset_univ A)
    exact hF.trans (h.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hM₀.le)))
  have hMomP (j : Fin (k+1)) :
      (∫⁻ y in A, ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|)) ∂P) ≤ ENNReal.ofReal M :=
    (hPExp hq hδ hδ' hBulk hW hL hgap hr₀ hr hScale k hH hLip hFin j).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hM₁.le))
  let f := ringGibbsLogRatio q W H
  have hTilt : P = Q.tilted f :=
    toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hBulk hWp hgap k hH hLip hFin
  have hI := (ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hBulk hWp hgap k hH hLip).1
  have h₀ := hRatio hq (by linarith) hWp hL hr hM.le Q H hLip hMomQ
  have h₁ := hRatio hq (by linarith) hWp hL hr hM.le P H hLip hMomP
  rw [hTilt] at hTailP h₁
  change tvDist P Q ≤ _
  rw [hTilt]
  exact tvDist_tilted_le_of_lintegral_abs_restrict Q (measurable_ringGibbsLogRatio q W hH)
    hI (measurableSet_incrementCube _ _) hd (show 0 ≤ C*α by positivity)
    hTailQ hTailP h₀ h₁ he

end NHBandPoisson
