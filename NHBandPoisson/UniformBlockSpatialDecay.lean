module

public import NHBandPoisson.RingFixedWidthDecay

/-! A common fraction and exponential rate for all positive widths. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

theorem boxResolventBlockMoment_le_largerPower {W ℓ : ℕ} (μ : Measure (BandMatrix W ℓ))
    [IsProbabilityMeasure μ] (a b : Fin ℓ) (z : ℂ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    boxResolventBlockMoment μ a b z p ≤ (boxResolventBlockMoment μ a b z q)^(p/q) := by
  let F (A : BandMatrix W ℓ) := extractBlock (shiftedBandMatrix A z)⁻¹ a b
  have hF : Measurable F := (measurable_extractBlock W a b).comp
    (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable)
  exact lintegral_squareMassPower_le_largerPower μ F hF hp hpq

noncomputable def blockMomentEnvelope (W : ℕ) (C c : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (W : ℝ)^17 * Real.exp (-c * d / W))

def GaussianBoxBlockDecay (W : ℕ) (K : Set ℂ) (p C c : ℝ) : Prop :=
  (∀ z ∈ K, ∀ ℓ : ℕ, ∀ a b : Fin ℓ, boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p ≤
    blockMomentEnvelope W C c (openBlockDistance a b)) ∧
  (∀ z ∈ K, ∀ m : ℕ, ∀ a b : Fin (m+3), boxResolventBlockMoment (matrixLaw W (m+3)) a b z p ≤
    blockMomentEnvelope W C c (cyclicBlockDistance a b))

theorem blockMomentEnvelope_mono {W d : ℕ} {C C' c c' : ℝ}
    (hC : C ≤ C') (hC' : 0 ≤ C') (hc : c' ≤ c) :
    blockMomentEnvelope W C c d ≤ blockMomentEnvelope W C' c' d := by
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (Real.exp_nonneg _)).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc) (by positivity)) (by positivity)))
    (by positivity)

theorem blockMomentEnvelope_rpow_le {W d : ℕ} {C c r : ℝ}
    (hW : 0 < W) (hC : 0 < C) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (blockMomentEnvelope W C c d)^r ≤ blockMomentEnvelope W (max 1 C) (r*c) d := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  let D := (W : ℝ)^17
  have hD : 1 ≤ D := one_le_pow₀ hw
  have hCD : 1 ≤ max 1 C * D := by
    exact (mul_le_mul (le_max_left (1:ℝ) C) hD zero_le_one (by positivity)).trans_eq' (one_mul 1)
  have hPow : (C*D)^r ≤ max 1 C * D :=
    (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hr).trans
      (Real.rpow_le_self_of_one_le hCD hr')
  unfold blockMomentEnvelope
  change (ENNReal.ofReal (C*D*Real.exp (-c*d/W)))^r ≤ _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    ← Real.exp_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [show (-c*(d:ℝ)/W)*r= -(r*c)*d/W by ring]
  exact mul_le_mul_of_nonneg_right hPow (Real.exp_nonneg _)

theorem GaussianBoxBlockDecay.weaken {W : ℕ} {K : Set ℂ} {p C C' c c' : ℝ}
    (h : GaussianBoxBlockDecay W K p C c) (hC : C ≤ C') (hC' : 0 ≤ C') (hc : c' ≤ c) :
    GaussianBoxBlockDecay W K p C' c' :=
  ⟨fun z hz ℓ a b ↦ (h.1 z hz ℓ a b).trans (blockMomentEnvelope_mono hC hC' hc),
   fun z hz m a b ↦ (h.2 z hz m a b).trans (blockMomentEnvelope_mono hC hC' hc)⟩

theorem GaussianBoxBlockDecay.smallerPower {W : ℕ} {K : Set ℂ} {p q C c : ℝ}
    (h : GaussianBoxBlockDecay W K q C c) (hW : 0 < W) (hC : 0 < C) (hp : 0 < p) (hpq : p ≤ q) :
    GaussianBoxBlockDecay W K p (max 1 C) ((p/q)*c) := by
  have hr : 0 ≤ p/q := (div_pos hp (hp.trans_le hpq)).le
  have hr' : p/q ≤ 1 := div_le_one_of_le₀ hpq (hp.trans_le hpq).le
  constructor
  · intro z hz ℓ a b
    exact (boxResolventBlockMoment_le_largerPower _ a b z hp hpq).trans
      ((ENNReal.rpow_le_rpow (h.1 z hz ℓ a b) hr).trans (blockMomentEnvelope_rpow_le hW hC hr hr'))
  · intro z hz m a b
    exact (boxResolventBlockMoment_le_largerPower _ a b z hp hpq).trans
      ((ENNReal.rpow_le_rpow (h.2 z hz m a b) hr).trans (blockMomentEnvelope_rpow_le hW hC hr hr'))

theorem exists_gaussianBoxBlockDecay_fixedWidth {W : ℕ} (hW : 0 < W)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 3/8 ∧ ∃ C > 0, ∃ c > 0, GaussianBoxBlockDecay W K p C c := by
  obtain ⟨p,hp,hp',C,hC,c,hc,hOpen,hRing⟩ := boxResolventBlockMoment_spatialDecay_fixedWidth hW hK hK'
  refine ⟨p,hp,hp',C,hC,c*(W:ℝ),by positivity, ?_⟩
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hMul : C ≤ C*(W : ℝ)^17 :=
    (mul_one C).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ hw) hC.le)
  have hEnvelope (d : ℕ) : ENNReal.ofReal (C * Real.exp (-c*d)) ≤ blockMomentEnvelope W C (c*W) d := by
    apply ENNReal.ofReal_le_ofReal
    rw [show -(c*(W:ℝ))*d/W = -c*d by field_simp [show (W:ℝ) ≠ 0 by positivity]]
    exact mul_le_mul_of_nonneg_right hMul (Real.exp_nonneg _)
  exact ⟨fun z hz ℓ a b ↦ (hOpen z hz ℓ a b).trans (hEnvelope _),
    fun z hz m a b ↦ (hRing z hz m a b).trans (hEnvelope _)⟩

theorem exists_gaussianBoxBlockDecay_boundedWidths {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty)
    (M : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 3/8 ∧ ∃ C > 0, ∃ c > 0,
      ∀ W : ℕ, 0 < W → W ≤ M → GaussianBoxBlockDecay W K p C c := by
  induction M with
  | zero =>
    refine ⟨3/8,by norm_num,le_rfl,1,one_pos,1,one_pos,?_⟩
    intro W hw hw'
    omega
  | succ M ih =>
    obtain ⟨q,hq,hq',A,hA,a,ha,hOld⟩ := ih
    obtain ⟨r,hr,_,B,hB,b,hb,hNew⟩ :=
      exists_gaussianBoxBlockDecay_fixedWidth (Nat.succ_pos M) hK hK'
    let p := min q r
    let C := max (max 1 A) (max 1 B)
    let c := min ((p/q)*a) ((p/r)*b)
    have hp : 0 < p := lt_min hq hr
    have hpq : p ≤ q := min_le_left ..
    have hpr : p ≤ r := min_le_right ..
    have hC : 0 < C := zero_lt_one.trans_le ((le_max_left ..).trans (le_max_left ..))
    have hc : 0 < c := lt_min (mul_pos (div_pos hp hq) ha) (mul_pos (div_pos hp hr) hb)
    refine ⟨p,hp,hpq.trans hq',C,hC,c,hc,?_⟩
    intro W hW hW'
    by_cases he : W=M+1
    · subst W
      exact (hNew.smallerPower hW hB hp hpr).weaken (le_max_right ..) hC.le (min_le_right ..)
    · exact ((hOld W hW (by omega)).smallerPower hW hA hp hpq).weaken
        (le_max_left ..) hC.le (min_le_left ..)

/-- The open and periodic block moments in Proposition 3.3 have a common
positive fractional exponent and rate for every positive width. -/
theorem exists_gaussianBoxBlockDecay_allWidths {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 3/8 ∧ ∃ C > 0, ∃ c > 0, ∀ W : ℕ, 0 < W →
      GaussianBoxBlockDecay W {z : ℂ | ‖z‖^2 ≤ 1-δ} p C c := by
  let K : Set ℂ := {z | ‖z‖^2 ≤ 1-δ}
  have hR : 0 ≤ 1-δ := sub_nonneg.mpr hδ'
  have hKeq : K = Metric.closedBall 0 (Real.sqrt (1-δ)) := by
    ext z
    rw [mem_closedBall_zero_iff]
    change ‖z‖^2 ≤ 1-δ ↔ ‖z‖ ≤ Real.sqrt (1-δ)
    rw [← sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _), Real.sq_sqrt hR]
  have hK : IsCompact K := hKeq ▸ isCompact_closedBall _ _
  have hK' : K.Nonempty := ⟨0,by simpa [K] using hR⟩
  obtain ⟨A,hA,U,hOpen⟩ := openBoxResolventBlockMoment_spatialDecay_largeWidth hδ hδ'
  obtain ⟨B,hB,V,hRing⟩ := ringBoxResolventBlockMoment_spatialDecay_largeWidth hδ hδ'
  let D := max A B
  have hD : 0 < D := hA.trans_le (le_max_left ..)
  let M := max 2 (max U V)
  obtain ⟨p,hp,hp',C,hC,c,hc,hSmall⟩ := exists_gaussianBoxBlockDecay_boundedWidths hK hK' M
  let C' := max C (max 1 D)
  let c' := min c ((p/(3/4))*(1/64))
  have hC' : 0 < C' := hC.trans_le (le_max_left ..)
  have hc' : 0 < c' := lt_min hc (by positivity)
  refine ⟨p,hp,hp',C',hC',c',hc',?_⟩
  intro W hW
  by_cases hWM : W ≤ M
  · exact (hSmall W hW hWM).weaken (le_max_left ..) hC'.le (min_le_left ..)
  · have hWM' : M ≤ W := by omega
    have hW2 : 2 ≤ W := (le_max_left ..).trans hWM'
    have hWU : U ≤ W := ((le_max_left ..).trans (le_max_right ..)).trans hWM'
    have hWV : V ≤ W := ((le_max_right ..).trans (le_max_right ..)).trans hWM'
    have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
    have hLarge : GaussianBoxBlockDecay W K (3/4) D (1/64) := by
      have hExp (d : ℕ) : -(d : ℝ)/(64*(W : ℝ)) = -(1/64)*(d : ℝ)/W := by ring
      constructor
      · intro z hz ℓ a b
        refine (hOpen W hWU hW2 z hz ℓ a b).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hExp]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hw (by decide)) (by positivity) hD.le
      · intro z hz m a b
        refine (hRing W hWV hW2 z hz m a b).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hExp]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
          (by positivity)) (Real.exp_nonneg _)
    exact (hLarge.smallerPower hW hD hp (by linarith)).weaken (le_max_right ..) hC'.le (min_le_right ..)

end NHBandPoisson
