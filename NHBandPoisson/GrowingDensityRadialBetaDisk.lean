module

public import NHBandPoisson.GrowingDensityRadialDiskAssembly
public import NHBandPoisson.GrowingDensityRadialBetaGlobal
public import NHBandPoisson.GrowingDensityBetaQuotient
public import NHBandPoisson.GrowingDensityClippedLocalScore

/-! The finite disk expansion for the physical beta response and clipped
open-path increments at the two bonds incident to the pin. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

set_option maxHeartbeats 1600000 in
/-- Step 6 with the exact beta law. The inputs are the reference disk
comparison and the good-event, prefactor, and moment bounds on the path. -/
theorem exists_growingDensityRadialBetaDisk_expansion_error {δ M : ℝ}
    (hδ : 0<δ) (hM : 0≤M) :
    ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ {n k : ℕ}
      (μ : Measure (Fin (k+1)→ℝ)) [IsProbabilityMeasure μ]
      {q η σ εMean εCov eDisk F v₀ ml mr : ℝ}
      (_ : 0≤q) (_ : q≤1-δ) (_ : 2≤δ*((n:ℝ)+2))
      (_ : 0≤η) (_ : η≤1) (_ : 0≤σ) (_ : σ≤1) (_ : |v₀|≤M)
      (pin : ℤ) (l r : Fin (k+1)) (v : (Fin (k+1)→ℝ)→ℝ)
      (_ : Measurable v) (_ : ∀ x, -1≤v x)
      (good : Set (Fin (k+1)→ℝ)) (_ : MeasurableSet good)
      (_ : ∀ x∈good, |x l|≤η ∧ |x r|≤η)
      (_ : ∀ x∈good, growingDensityLocalTilt q (x l) (x r) 1≤1-δ)
      (_ : ∀ x∈good, |v x-v₀|≤σ),
      let W := (n:ℝ)+2
      let Y := growingDensityClippedPath (n:=k+1) pin
      let a := growingDensityPathOffset pin l
      let b := growingDensityPathOffset pin r
      let t (x : Fin (k+1)→ℝ) := growingDensityLocalTilt q (x l) (x r) 1
      let G := growingDensityHessianGreen q
      |F-(∫ x,growingDensityRadialBetaResponse n (v x) (t x) ∂μ)|≤eDisk →
      |growingDensityClippedMean μ W Y a-ml|≤εMean →
      |growingDensityClippedMean μ W Y b-mr|≤εMean →
      |growingDensityClippedSecondMoment μ W Y a a-G 0|≤εCov →
      |growingDensityClippedSecondMoment μ W Y a b-G (a-b)|≤εCov →
      |growingDensityClippedSecondMoment μ W Y b b-G 0|≤εCov →
      |F-(q+growingDensityRadialMomentCorrection q v₀ ml mr (G 0) (G (a-b)) (G 0)/W)|≤
        eDisk+q*(C*η^3+3*D/W^2+((C+1)*(M+2/δ^2)*η+3*σ)/W)+
          q*(3*W+4+M+1/δ)*μ.real goodᶜ+(q/W)*((2/3)*εMean+(1/3)*εCov) := by
  obtain ⟨C,hC,hExpand⟩ := exists_growingDensityRadialDisk_expansion_error
  obtain ⟨D,hD,hQuot⟩ := exists_growingDensityPinBeta_quotient_expansion hδ (by linarith : 0≤M+1)
  refine ⟨C,hC,D,hD.le,?_⟩
  intro n k μ _ q η σ εMean εCov eDisk F v₀ ml mr hq hqδ hWidth
    hη hη₁ hσ hσ₁ hv₀ pin l r v hvm hv good hGood hBox hMargin hPref
    W Y a b t G hDisk hMeanl hMeanr hCovll hCovlr hCovrr
  let R (x : Fin (k+1)→ℝ) := growingDensityRadialBetaResponse n (v x) (t x)
  have hW : 1≤W := by dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have htM : Measurable t := by unfold t growingDensityLocalTilt; fun_prop
  have hRM : Measurable R :=
    (measurable_growingDensityRadialBetaResponse n).comp (hvm.prodMk htM)
  have hR (x : Fin (k+1)→ℝ) : |R x|≤3*W*q :=
    abs_growingDensityRadialBetaResponse_localTilt_le n (hv x) hq (x l) (x r)
  have hYa (x : Fin (k+1)→ℝ) (hx : x∈good) : Y a x=x l := by
    simp only [Y,a,growingDensityClippedPath,growingDensityExtendPath_offset]
    exact openPathSmoothClipCoordinate_eq ((hBox x hx).1.trans hη₁)
  have hYb (x : Fin (k+1)→ℝ) (hx : x∈good) : Y b x=x r := by
    simp only [Y,b,growingDensityClippedPath,growingDensityExtendPath_offset]
    exact openPathSmoothClipCoordinate_eq ((hBox x hx).2.trans hη₁)
  have hYBox (x : Fin (k+1)→ℝ) (hx : x∈good) : |Y a x|≤η ∧ |Y b x|≤η := by
    simpa only [hYa x hx,hYb x hx] using hBox x hx
  have hTilt (x : Fin (k+1)→ℝ) (hx : x∈good) :
      t x=growingDensityLocalTilt q (Y a x) (Y b x) 1 := by rw [hYa x hx,hYb x hx]
  have hBeta (x : Fin (k+1)→ℝ) (hx : x∈good) :
      |R x-(t x+(t x*v x-(t x)^2/(1-t x))/W)|≤D*t x/W^2 := by
    have hV : |v x|≤M+1 := by
      have heq : v x=v x-v₀+v₀ := by ring
      conv_lhs => rw [heq]
      exact (abs_add_le _ _).trans (add_le_add ((hPref x hx).trans hσ₁) hv₀ |>.trans_eq (add_comm _ _))
    have ht₀ : 0≤t x := (growingDensityLocalTilt_nonneg_and_le hq (x l) (x r)).1
    exact abs_growingDensityRadialBetaResponse_sub_le_of_quotient n (v x) (t x) _
      (hQuot n (v x) (t x) (hv x) hV ⟨ht₀,hMargin x hx⟩ hWidth)
  exact hExpand μ hq hqδ hδ hW hη hη₁ hD.le hM hσ hv₀ Y a b
    (measurable_growingDensityClippedPath pin) (abs_growingDensityClippedPath_le pin)
    good hGood hYBox t v R hRM hR hTilt hMargin hPref hBeta hDisk
    hMeanl hMeanr hCovll hCovlr hCovrr

end NHBandPoisson
