module

public import NHBandPoisson.GrowingDensityReferenceMomentGeometry
public import NHBandPoisson.GrowingDensityDiskPrecursors

/-! The explicit reference-ring disk inputs follow from local estimates
on the actual pinned marginal and the reference disk comparison. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

set_option maxHeartbeats 1600000 in
theorem exists_growingDensityActualPinnedDiskInputs {δ K B M L : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hK : 0≤K) (hB : 0≤B) (hM : 0≤M) (hL : 0≤L) :
    ∃ L₁≥L, ∀ {n : ℕ} (k : ℕ) (κ : ℝ) (r : Fin (n+2)) (q v₀ : ℝ) (b : ℝ→ℤ→ℝ),
      q∈Icc 0 (1-δ/2) → 12≤(δ/2)*((k:ℝ)+2) → (∀ j, |b q j|≤M) →
      ∀ good : Set (Fin (n+1)→ℝ), MeasurableSet good →
      let W := k+2
      let p := growingDensityMomentPadding (δ/2) W
      let η := growingDensityDiskGoodRadius K W
      let μ := growingDensityPinnedMarginalMeasure k r q
      n+1=2*r.val → 2*p+3≤r.val → η<1 →
      μ.real goodᶜ≤L*(W:ℝ)^(-(6:ℝ)) →
      (∀ a : Fin (n+1), (growingDensityPathOffset r.val a).natAbs≤2*p+2 →
        ∀ x∈good, |x a|≤η) →
      (∀ a : Fin (n+1), (growingDensityPathOffset r.val a).natAbs≤2*p+2 →
        ∀ x∈good, |growingDensityPinnedMarginalScore k r q a x|≤B) →
      (∀ a : Fin (n+1), (growingDensityPathOffset r.val a).natAbs≤2*p+2 →
        ∀ x∈good, |growingDensityPinnedMarginalScore k r q a x-b q (growingDensityPathOffset r.val a)|≤
          L*growingDensityDiskMomentRate W) →
      (∀ x∈good, growingDensityIncrementTilt r q x≤1-δ/4) →
      (∀ x∈good, |growingDensityPinnedBranchRatio k r q x-v₀|≤L*growingDensityDiskMomentRate W) →
      |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) q-
        (∫ x,growingDensityPinnedConditionalDiskResponse k r q x ∂μ)|≤L*(W:ℝ)^(-(5:ℝ)) →
      Nonempty (GrowingDensityRingDiskInputs δ κ W q K L₁ v₀ b) := by
  have hδ₂ : 0<δ/2 := by positivity
  have hδ₂' : δ/2≤1 := by linarith
  obtain ⟨Ccov,hCcov,Cmean,hCmean,hEst⟩ :=
    exists_growingDensityPinnedClipped_moment_rate hδ₂ hδ₂' hK hB hM hL
  let L₁ := max L (max Ccov Cmean)
  have hLL : L≤L₁ := le_max_left _ _
  have hCL : Ccov≤L₁ := (le_max_left Ccov Cmean).trans (le_max_right L _)
  have hML : Cmean≤L₁ := (le_max_right Ccov Cmean).trans (le_max_right L _)
  refine ⟨L₁,hLL,?_⟩
  intro n k κ r q v₀ b hq hWide hb good hGood W p η μ hr hPad hη₁ hBad hBox hPrefGood
    hPrefMean hMargin hRatio hDisk
  let z : ℂ := Real.sqrt q
  have hz : ‖z‖^2=q := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hq.1]
  have hzq : ‖z‖^2∈Icc 0 (1-δ/2) := hz ▸ hq
  let _ : IsProbabilityMeasure μ := by
    have h := isProbabilityMeasure_growingDensityPinnedMarginalMeasure k z r hδ₂ hzq hWide
    rw [hz] at h
    exact h
  have hWcast : (W:ℝ)=(k:ℝ)+2 := by unfold W; push_cast; rfl
  have hPadding : 6*Real.log (2*((k:ℝ)+2))/(δ/2)≤(p:ℝ) := by
    rw [← hWcast]
    exact growingDensityMomentPadding_ge (δ/2) W
  have hp : 1≤p := by
    have hlog : 0<Real.log (2*((k:ℝ)+2)) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have hs : 0<6*Real.log (2*((k:ℝ)+2))/(δ/2) := by positivity
    have h := hs.trans_le hPadding
    exact_mod_cast (show 0<p by exact_mod_cast h)
  have hScore (i : ℤ) (hi : i∈({(-1:ℤ),0}:Set ℤ)) :=
    hEst k r q hq hWide i p p (b q) hb good hGood
      (by simpa only [η,growingDensityDiskGoodRadius,hWcast] using hη₁)
      hPadding hPadding (by simpa only [hWcast] using hBad)
      (growingDensityCenteredMomentWindow_interior r hr hPad hi)
      (fun a ha ↦ by
        have h := hBox a (growingDensityCenteredMomentWindow_bound r hi a ha)
        simpa only [η,growingDensityDiskGoodRadius,hWcast] using h)
      (fun a ha ↦ hPrefGood a (growingDensityCenteredMomentWindow_bound r hi a ha.le))
      (fun a ha ↦ by
        have hx := hPrefMean a (growingDensityCenteredMomentWindow_bound r hi a (by omega))
        simpa only [growingDensityDiskMomentRate,hWcast] using hx)
  obtain ⟨l,s,hl,hs,hlo,hso⟩ := exists_growingDensityCenteredIncidentBonds r hr (by omega)
  have hloc (y : Fin (n+1)→ℝ) : growingDensityIncrementTilt r q y=
      growingDensityLocalTilt q (y l) (y s) 1 :=
    growingDensityIncrementTilt_eq_incident_localTilt r l s hl hs q y
  have hPow (p : ℝ) : 0≤(W:ℝ)^p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hIncOffset (j : ℤ) (hj : j∈({(-1:ℤ),0}:Set ℤ)) : (-1-j).natAbs≤p := by
    rcases (show j=(-1) ∨ j=0 by simpa using hj) with rfl | rfl
    · simp
    · simpa using hp
  refine ⟨{
    length:=n
    law:=μ.toProbabilityMeasure
    pin:=r.val
    left:=l
    right:=s
    left_offset:=hlo
    right_offset:=hso
    prefactor:=growingDensityPinnedBranchRatio k r q
    prefactor_measurable:=measurable_growingDensityPinnedBranchRatio k r hδ₂ hq hWide
    prefactor_nonneg:=growingDensityPinnedBranchRatio_ge_neg_one k r hδ₂ hq hWide
    good:=good
    good_measurable:=hGood
    good_box:=?_
    good_margin:=?_
    good_prefactor:=?_
    bad_probability:=?_
    disk_comparison:=?_
    means:=?_
    second_moments:=?_ }⟩
  · intro x hx
    exact ⟨hBox l (by rw [hlo]; simp) x hx,hBox s (by rw [hso]; simp) x hx⟩
  · intro x hx
    rw [← hloc]
    exact hMargin x hx
  · intro x hx
    exact (hRatio x hx).trans (mul_le_mul_of_nonneg_right hLL (hPow _))
  · exact hBad.trans (mul_le_mul_of_nonneg_right hLL (hPow _))
  · have hEq (x : Fin (n+1)→ℝ) : growingDensityPinnedConditionalDiskResponse k r q x=
        growingDensityRadialBetaResponse (W-2) (growingDensityPinnedBranchRatio k r q x)
          (growingDensityLocalTilt q (x l) (x s) 1) := by
      unfold growingDensityPinnedConditionalDiskResponse
      rw [hloc]
      have hWk : W-2=k := by unfold W; omega
      rw [hWk]
    simpa only [Measure.coe_toProbabilityMeasure,← hEq] using hDisk.trans
      (mul_le_mul_of_nonneg_right hLL (hPow (-(5:ℝ))))
  · intro Y j hj
    have hm := (hScore j hj).2
    simpa only [Measure.coe_toProbabilityMeasure,hWcast,growingDensityDiskMomentRate,growingDensityFrozenMean] using
      hm.trans (mul_le_mul_of_nonneg_right hML (by rw [← hWcast]; exact hPow _))
  · intro Y j hj t ht
    have hcov := (hScore (-1) (by simp)).1 j t (hIncOffset j hj) (hIncOffset t ht)
    simpa only [Measure.coe_toProbabilityMeasure,hWcast,growingDensityDiskMomentRate] using
      hcov.trans (mul_le_mul_of_nonneg_right hCL (by rw [← hWcast]; exact hPow _))

end NHBandPoisson
