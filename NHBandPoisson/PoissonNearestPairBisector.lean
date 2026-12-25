module

public import NHBandPoisson.PoissonNearestGapFractionLaw

/-! The two endpoint winners exchange their mutual order at their
bisector. Its fraction of the segment tends to the gap fraction. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def pairBisectorFraction (r : ℝ) (p : ℂ × ℂ) : ℝ :=
  (‖p.2‖^2 - ‖p.1‖^2) / (2*r*(p.2.re - p.1.re))

def nearestPairGapBisectorFraction (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  let R := p.1.1 + r*p.2.1
  (R+p.1.1)*p.2.1 / (2*(R*Real.cos p.2.2 - p.1.1*Real.cos p.1.2))

theorem measurable_nearestPairGapBisectorFraction (r : ℝ) :
    Measurable (nearestPairGapBisectorFraction r) := by
  unfold nearestPairGapBisectorFraction
  fun_prop

private theorem sq_norm_sub_ofReal (p : ℂ) (x : ℝ) :
    ‖p - (x : ℂ)‖^2 = ‖p‖^2 - 2*x*p.re + x^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

theorem mem_Ioo_pairBisectorFraction {r : ℝ} (hr : 0 < r) {p : ℂ × ℂ}
    (hp : p ∈ distinctNearestPairEligible 0 (r : ℂ)) :
    pairBisectorFraction r p ∈ Ioo 0 1 := by
  have h₀ : ‖p.1‖^2 < ‖p.2‖^2 := by
    have h : ‖p.1‖ < ‖p.2‖ := by simpa only [dist_zero_right] using hp.1
    exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
  have h₁ : ‖p.2-(r : ℂ)‖^2 < ‖p.1-(r : ℂ)‖^2 :=
    pow_lt_pow_left₀ (by simpa only [dist_eq_norm] using hp.2) (norm_nonneg _) (by decide)
  rw [sq_norm_sub_ofReal, sq_norm_sub_ofReal] at h₁
  have hNum : 0 < ‖p.2‖^2 - ‖p.1‖^2 := sub_pos.mpr h₀
  have hDen : ‖p.2‖^2 - ‖p.1‖^2 < 2*r*(p.2.re-p.1.re) := by linarith
  exact ⟨div_pos hNum (hNum.trans hDen), (div_lt_one (hNum.trans hDen)).mpr hDen⟩

theorem dist_pairBisectorFraction_eq {r : ℝ} (hr : 0 < r) {p : ℂ × ℂ}
    (hp : p ∈ distinctNearestPairEligible 0 (r : ℂ)) :
    dist p.1 ((r*pairBisectorFraction r p : ℝ) : ℂ) =
      dist p.2 ((r*pairBisectorFraction r p : ℝ) : ℂ) := by
  have hFrac := (mem_Ioo_pairBisectorFraction hr hp).1
  have hDen : 2*r*(p.2.re-p.1.re) ≠ 0 := fun h ↦ hFrac.ne' (by simp [pairBisectorFraction, h])
  have hId := div_mul_cancel₀ (‖p.2‖^2-‖p.1‖^2) hDen
  change pairBisectorFraction r p * (2*r*(p.2.re-p.1.re)) = _ at hId
  have hEq : dist p.1 ((r*pairBisectorFraction r p : ℝ) : ℂ)^2 =
      dist p.2 ((r*pairBisectorFraction r p : ℝ) : ℂ)^2 := by
    simp only [dist_eq_norm, sq_norm_sub_ofReal]
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg (by decide)).mp hEq

theorem nearestPairGapBisectorFraction_coordinates {r : ℝ} (hr : 0 < r) (p : ℂ × ℂ) :
    nearestPairGapBisectorFraction r (nearestPairGapCoordinates r p) = pairBisectorFraction r p := by
  simp only [nearestPairGapBisectorFraction, nearestPairGapCoordinates, Complex.polarCoord_apply]
  rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel]
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_cos_arg, ← mul_div_assoc, div_div]
  unfold pairBisectorFraction
  rw [show (‖p.2‖+‖p.1‖)*(‖p.2‖-‖p.1‖) = ‖p.2‖^2-‖p.1‖^2 by ring,
    show r*(2*(p.2.re-p.1.re)) = 2*r*(p.2.re-p.1.re) by ring]

theorem ae_nearestPairGapLimitLaw_posRange :
    ∀ᵐ p ∂nearestPairGapLimitLaw, 0 < p.1.1 ∧ 0 < p.2.1 ∧ p.2.1 < Real.cos p.2.2 - Real.cos p.1.2 := by
  have hMeas : Measurable (fun p ↦ ENNReal.ofReal (normalizedNearestPairGapLimitDensity p)) :=
    (measurable_nearestPairGapLimitDensity.const_mul _).ennreal_ofReal
  rw [nearestPairGapLimitLaw, ae_withDensity_iff hMeas]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_polarPairPositiveRadii] with p hp h
  refine ⟨hp.1.1, hp.2.1, ?_⟩
  by_contra hn
  simp [normalizedNearestPairGapLimitDensity, nearestPairGapLimitDensity, hn] at h

theorem nearestPairGapBisectorFraction_zero {p : (ℝ × ℝ) × (ℝ × ℝ)} (hρ : 0 < p.1.1) :
    nearestPairGapBisectorFraction 0 p = nearestPairGapFraction p := by
  dsimp only [nearestPairGapBisectorFraction, nearestPairGapFraction]
  rw [show p.1.1 + 0*p.2.1 = p.1.1 by ring, ← two_mul p.1.1]
  rw [show 2*(p.1.1*Real.cos p.2.2-p.1.1*Real.cos p.1.2) =
      (2*p.1.1)*(Real.cos p.2.2-Real.cos p.1.2) by ring,
    mul_div_mul_left _ _ (by positivity : 2*p.1.1 ≠ 0)]

theorem continuousAt_nearestPairGapBisectorFraction {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hρ : 0 < p.1.1) (hD : 0 < Real.cos p.2.2-Real.cos p.1.2) :
    ContinuousAt (fun v : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ nearestPairGapBisectorFraction v.1 v.2) (0,p) := by
  let R (v : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := v.2.1.1 + v.1*v.2.2.1
  let N (v : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := (R v + v.2.1.1)*v.2.2.1
  let D (v : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    2*(R v*Real.cos v.2.2.2 - v.2.1.1*Real.cos v.2.1.2)
  have hN : Continuous N := by unfold N R; fun_prop
  have hDen : Continuous D := by unfold D R; fun_prop
  have hD₀ : D (0,p) = (2*p.1.1)*(Real.cos p.2.2-Real.cos p.1.2) := by
    dsimp [D, R]
    ring
  change ContinuousAt (fun v ↦ N v / D v) (0,p)
  have hNe : D (0,p) ≠ 0 := hD₀.symm ▸ mul_ne_zero (by positivity) hD.ne'
  exact hN.continuousAt.div hDen.continuousAt hNe

theorem tendsto_nearestPairGapBisectorFraction {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hρ : 0 < p.1.1) (hS : 0 < p.2.1) (h : p.2.1 < Real.cos p.2.2 - Real.cos p.1.2) :
    Tendsto (fun r ↦ nearestPairGapBisectorFraction r p) (𝓝 0) (𝓝 (nearestPairGapFraction p)) := by
  have hc := continuousAt_nearestPairGapBisectorFraction hρ (hS.trans h)
  have ht : Tendsto (fun r : ℝ ↦ (r,p)) (𝓝 0) (𝓝 ((0 : ℝ),p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h' := hc.tendsto.comp ht
  change Tendsto (fun r ↦ nearestPairGapBisectorFraction r p) (𝓝 0)
      (𝓝 (nearestPairGapBisectorFraction 0 p)) at h'
  simpa only [nearestPairGapBisectorFraction_zero hρ] using h'

end NHBandPoisson.PlanarPoissonSample
