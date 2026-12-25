module

public import NHBandPoisson.OpenCompanionScale
public import NHBandPoisson.FiniteDensityFromInverseMoment
public import NHBandPoisson.UnfoldedDiskGeometry

/-! Lemma 5.2 reduces to the marked pair average and the open-path
second inverse-mark moment. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

/-- The normalized second inverse-mark density of an ordinary Gaussian path. -/
noncomputable def openSecondInverseMarkDensity (W ℓ : ℕ) : ℂ → ℝ≥0∞ :=
  boxMarkedDensity (W := W) (ℓ := ℓ) (fun p ↦ OpenAdjacent p.1.1 p.2.1)
    (boxSpectralInversePowerMark OpenAdjacent 2)

/-- The open-path second moment estimate in Proposition 5.1. -/
def OpenSecondInverseMarkBound (δ C : ℝ) (M : ℕ) : Prop :=
  ∀ W ℓ : ℕ, 0<W → M≤ℓ → ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
    openSecondInverseMarkDensity W ℓ z≤ENNReal.ofReal C

private theorem ofReal_expectedOpenDiskMultipleHit_le_expectedOpenDiskCount (W ℓ : ℕ)
    (u : ℂ) (r : ℝ) :
    ENNReal.ofReal (expectedOpenDiskMultipleHit W ℓ u r)≤expectedOpenDiskCount W ℓ u r := by
  let μ := openMatrixLaw W ℓ
  let F (A : BandMatrix W ℓ) := (eigenvalueCountIn A (ball u r):ℝ)
  let G (A : BandMatrix W ℓ) := multipleHitCount (F A)
  change ENNReal.ofReal (∫ A, G A ∂μ)≤∫⁻ A, ENNReal.ofReal (F A) ∂μ
  by_cases hG : Integrable G μ
  · rw [ofReal_integral_eq_lintegral_ofReal hG]
    · apply lintegral_mono
      intro A
      apply ENNReal.ofReal_le_ofReal
      unfold G multipleHitCount
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg _
    · exact ae_of_all _ fun A ↦ by unfold G multipleHitCount; split_ifs <;> positivity
  · rw [integral_undef hG,ENNReal.ofReal_zero]
    exact zero_le

set_option maxHeartbeats 2300000 in
theorem exists_openDiskMultipleHitBound_of_pairAverage_and_inverseMoment
    {δ A C : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hA : 0<A) (hC : 0≤C) {M : ℕ} (hM : 0<M)
    (hPair : OpenMarkedPairLocalAverage A) (hMoment : OpenSecondInverseMarkBound (δ/8) C M) :
    ∃ D>0, OpenDiskMultipleHitBound δ D M := by
  let a := δ/64
  let B := Real.sqrt (C/Real.pi)
  have ha : 0<a := by unfold a; positivity
  have ha' : a≤1 := by unfold a; linarith
  have hB : 0≤B := Real.sqrt_nonneg _
  have hδ₄ : 0<δ/4 := by positivity
  have hδ₄' : δ/4≤1 := by linarith
  obtain ⟨D,hD,hSmall⟩ := exists_openRowMarkedCompanion_smallDisk_le_atScale hδ₄ hδ₄' hB hA ha ha' hPair
  let t₀ := a*Real.log 2/8
  have ht₀ : 0<t₀ := div_pos (mul_pos ha (Real.log_pos (by norm_num))) (by norm_num)
  let K := max (Real.sqrt (C*D)) (B/Real.sqrt t₀)+1
  have hK : 0<K := by
    unfold K
    have h := (Real.sqrt_nonneg (C*D)).trans (le_max_left _ (B/Real.sqrt t₀))
    linarith
  refine ⟨K,hK,?_⟩
  intro W ℓ hW hℓ' u r hr hrBulk
  have hℓ := hM.trans_le hℓ'
  let m := ((W*ℓ:ℕ):ℝ)
  let Q := Real.pi*r^2
  let t := r*Real.sqrt m*Real.log (2*m)
  let R := a/Real.sqrt m
  have hQ : 0≤Q := by unfold Q; positivity
  have hm₁ : 1≤m := by
    change (1:ℝ)≤((W*ℓ:ℕ):ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos hW hℓ))
  have hm : 0<m := zero_lt_one.trans_le hm₁
  have hs : 0<Real.sqrt m := Real.sqrt_pos.mpr hm
  have hL : Real.log 2≤Real.log (2*m) := Real.log_le_log (by norm_num) (by linarith only [hm₁])
  have hL₀ : 0≤Real.log (2*m) := (Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans hL
  have hμ := hMoment W ℓ hW hℓ'
  have hDen : ∀ z∈bulk (δ/4), finiteOpenDensity W ℓ z≤ENNReal.ofReal B :=
    finiteOpenDensity_le_of_inverseMoment (by linarith : δ/8<δ/4) hC hW hℓ hμ
  have hu : u∈bulk (δ/2) := hrBulk (mem_ball_self hr)
  have hR : R≤a := by
    refine div_le_self ha.le ?_
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
  have hWide : ball u (4*R)⊆bulk (δ/4) := by
    refine ball_subset_closedBall.trans ?_
    have h := unfolded_closedBall_subset_bulk (by positivity : 0<δ/2) (by linarith : δ/2≤1)
      (show (0:ℝ)<1 by norm_num) (u := 0) (r := 4*R) hu (by
        rw [norm_zero,zero_add,div_one]
        unfold a at hR
        linarith)
    simpa only [Complex.ofReal_one,zero_div,add_zero,div_one,show δ/2/2=δ/4 by ring] using h
  have hOverlap : ∀ᵐ x ∂(volume : Measure ℂ).restrict (ball u r),
      openSecondInverseMarkDensity W ℓ x≤ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := ball u r) measurableSet_ball,
      ae_restrict_of_ae (s := ball u r) hμ] with x hx h
    have hMargin : 1-δ/2≤1-δ/8 := by linarith only [hδ]
    exact h (show x∈bulk (δ/8) from (hrBulk hx : ‖x‖^2≤1-δ/2).trans hMargin)
  change expectedOpenDiskMultipleHit W ℓ u r≤K*m*Q*Real.sqrt t
  by_cases hrR : 8*r≤R
  · refine (expectedOpenDiskMultipleHit_le_of_markedBounds hW hℓ u hr hC hD.le hOverlap
      (fun i ↦ hSmall W ℓ hW i u hr hrR hWide (fun x hx ↦ hDen x (hWide hx)))).trans ?_
    have hK' : Real.sqrt (C*D)≤K := by unfold K; linarith only [le_max_left (Real.sqrt (C*D)) (B/Real.sqrt t₀)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK' hm.le) hQ) (Real.sqrt_nonneg _)
  · have ht : t₀≤t := by
      have hr' : a/8≤r*Real.sqrt m := by
        have h := (div_le_iff₀ hs).mp (le_of_lt (lt_of_not_ge hrR))
        linarith only [h]
      unfold t₀ t
      rw [show a*Real.log 2/8=(a/8)*Real.log 2 by ring]
      exact mul_le_mul hr' hL (Real.log_pos (by norm_num)).le (by positivity)
    have hBall : ∀ x∈ball u r, finiteOpenDensity W ℓ x≤ENNReal.ofReal B := by
      intro x hx
      have hMargin : 1-δ/2≤1-δ/4 := by linarith only [hδ]
      exact hDen x (show x∈bulk (δ/4) from (hrBulk hx : ‖x‖^2≤1-δ/2).trans hMargin)
    have hTot := (ofReal_expectedOpenDiskMultipleHit_le_expectedOpenDiskCount W ℓ u r).trans
      (expectedOpenDiskCount_le_of_pointwise_density hW hℓ u r _ hBall)
    rw [complexVolume_ball_eq_ofReal u hr.le,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (W*ℓ)),← ENNReal.ofReal_mul (mul_nonneg hm.le hB)] at hTot
    have hReal : expectedOpenDiskMultipleHit W ℓ u r≤m*B*Q :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hm.le hB) hQ)).mp hTot
    have hCoef : B≤K*Real.sqrt t := by
      have hS₀ := Real.sqrt_pos.mpr ht₀
      have hK' : B/Real.sqrt t₀≤K := by unfold K; linarith only [le_max_right (Real.sqrt (C*D)) (B/Real.sqrt t₀)]
      exact ((div_le_iff₀ hS₀).mp hK').trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hK.le)
    calc
      _ ≤ m*B*Q := hReal
      _ ≤ m*(K*Real.sqrt t)*Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef hm.le) hQ
      _ = _ := by ring

end NHBandPoisson
