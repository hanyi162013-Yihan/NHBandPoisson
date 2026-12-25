module

public import NHBandPoisson.GrowingDensityMeasurableCoordinateIBP
public import NHBandPoisson.GrowingDensityPinnedMarginalDerivative
public import NHBandPoisson.GrowingDensityReferenceBetaDisk
public import NHBandPoisson.GrowingDensityClippedMomentRate

/-! The exact pinned Gibbs marginal satisfies the finite Step 5 clipped
moment estimates. Only the good-box and local prefactor estimates enter. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def growingDensityPinnedMarginalScore (k : ℕ) {n : ℕ} (r : Fin (n+2)) (q : ℝ)
    (j : Fin (n+1)) (y : Fin (n+1)→ℝ) : ℝ :=
  growingDensityPartialDeriv j (fun x ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q x)) y

set_option maxHeartbeats 1400000 in
theorem exists_growingDensityPinnedClipped_moment_errors :
    ∃ C ≥ (0:ℝ), ∀ {n : ℕ} (k : ℕ) (r : Fin (n+2)) {q δ η B σ M : ℝ},
      0<δ → δ≤1 → q∈Icc 0 (1-δ) → 12≤δ*((k:ℝ)+2) →
      0≤η → η<1 → 0≤B → 0≤σ → 0≤M →
      ∀ (i : ℤ) (mCov mMean : ℕ) (b : ℤ→ℝ), (∀ j, |b j|≤M) →
      ∀ good : Set (Fin (n+1)→ℝ), MeasurableSet good →
      (∀ j, (i-j).natAbs<mMean+mCov+1 →
        ∃ a : Fin (n+1), growingDensityPathOffset r.val a=j ∧ 0<a.val ∧ a.val+1<n+1) →
      (∀ a : Fin (n+1), (i-growingDensityPathOffset r.val a).natAbs≤mMean+mCov+1 →
        ∀ x∈good, |x a|≤η) →
      (∀ a : Fin (n+1), (i-growingDensityPathOffset r.val a).natAbs<mMean+mCov+1 →
        ∀ x∈good, |growingDensityPinnedMarginalScore k r q a x|≤B) →
      (∀ a : Fin (n+1), (i-growingDensityPathOffset r.val a).natAbs<mMean →
        ∀ x∈good, |growingDensityPinnedMarginalScore k r q a x-b (growingDensityPathOffset r.val a)|≤σ) →
      let W := (k:ℝ)+2
      let A := 20+3*q*W
      let μ := growingDensityPinnedMarginalMeasure k r q
      let Y := growingDensityClippedPath (n:=n+1) r.val
      let εCov := (72/δ^2) * (W*C*η^3+B*η+(W*6*2+1+2*A)*μ.real goodᶜ+
        (1+(2/3)*W*(2:ℝ)^2)*(1-δ/2)^mCov)
      (∀ u v, (i-u).natAbs≤mMean → (i-v).natAbs≤mMean →
        |growingDensityClippedSecondMoment μ W Y u v-growingDensityHessianGreen q (u-v)|≤εCov) ∧
      |growingDensityClippedMean μ W Y i-(∑' j,growingDensityHessianGreen q (i-j)*b j)| ≤
        (72/δ^2)*(W*C*η^3+σ+(W*6+(A+M))*μ.real goodᶜ+εCov/9+
          ((2/3)*W*2+M)*(1-δ/2)^mMean) := by
  obtain ⟨C,hC,hExpand⟩ := exists_growingDensityClippedPath_moment_errors
  refine ⟨C,hC,?_⟩
  intro n k r q δ η B σ M hδ hδ₁ hq hWide hη hη₁ hB hσ hM
    i mCov mMean b hb good hGood hInterior hSmall hPrefGood hPrefMean W A μ Y εCov
  let z : ℂ := Real.sqrt q
  have hz : ‖z‖^2=q := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hq.1]
  have hzq : ‖z‖^2∈Icc 0 (1-δ) := hz ▸ hq
  have hW : 0≤W := by unfold W; positivity
  have hA : 0≤A := by
    unfold A W
    have hq₀ := hq.1
    positivity
  let L (x : Fin (n+1)→ℝ) := Real.log (growingDensityPinnedMarginalPrefactor k r q x)
  have hMeas : Measurable L :=
    Real.measurable_log.comp (measurable_growingDensityPinnedMarginalPrefactor k r hδ hq hWide)
  have hD (j : Fin (n+1)) (y : Fin (n+1)→ℝ) :
      DifferentiableAt ℝ (fun t ↦ L (openPathCoordinateShift y j t)) 0 :=
    differentiableAt_log_growingDensityPinnedMarginalPrefactor_coordinate k r hδ hq hWide y j 0
  have hMeasD (j : Fin (n+1)) : Measurable (growingDensityPartialDeriv j L) :=
    measurable_growingDensityPartialDeriv_of_coordinate j hMeas (hD j)
  have hMass : Integrable (fun y ↦ Real.exp (L y-W*openPathPotential (fun _ ↦ q) y)) := by
    have h := integrable_growingDensityPinnedMarginalGibbsWeight k z r hδ hzq hWide
    rw [hz] at h
    exact h
  have hScore (j : Fin (n+1)) (y : Fin (n+1)→ℝ) : |growingDensityPartialDeriv j L y|≤A :=
    abs_growingDensityPartialDeriv_log_pinnedMarginalPrefactor_le k r hδ hq hWide y j
  have h := hExpand hq.1 hδ hδ₁ hq.2 hW hη hη₁ hA hB hσ hM (r.val:ℤ) i mCov mMean
    L hMeas (fun j ↦ differentiableAt_growingDensitySlice_of_coordinate j (hD j))
    hMeasD hMass hScore b hb good hGood hInterior hSmall hPrefGood hPrefMean
  dsimp only at h
  rw [← growingDensityPinnedMarginalMeasure_eq_normalizedGibbs k r hδ hq hWide] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- On the paper's good box, logarithmic covariance and mean padding
gives the (W^{-1/40}) errors for the actual normalized marginal. -/
theorem exists_growingDensityPinnedClipped_moment_rate {δ K B M L : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hK : 0≤K) (hB : 0≤B) (hM : 0≤M) (hL : 0≤L) :
    ∃ Ccov ≥ (0:ℝ), ∃ Cmean ≥ (0:ℝ), ∀ {n : ℕ} (k : ℕ) (r : Fin (n+2)) (q : ℝ),
      q∈Icc 0 (1-δ) → 12≤δ*((k:ℝ)+2) →
      ∀ (i : ℤ) (mCov mMean : ℕ) (b : ℤ→ℝ), (∀ j, |b j|≤M) →
      ∀ good : Set (Fin (n+1)→ℝ), MeasurableSet good →
      let W := (k:ℝ)+2
      let η := K*Real.sqrt (Real.log (2*W)/W)
      let p := W^(-(1/40:ℝ))
      let μ := growingDensityPinnedMarginalMeasure k r q
      let Y := growingDensityClippedPath (n:=n+1) r.val
      η<1 → 6*Real.log (2*W)/δ≤(mCov:ℝ) → 6*Real.log (2*W)/δ≤(mMean:ℝ) →
      μ.real goodᶜ≤L*W^(-(6:ℝ)) →
      (∀ j, (i-j).natAbs<mMean+mCov+1 →
        ∃ a : Fin (n+1), growingDensityPathOffset r.val a=j ∧ 0<a.val ∧ a.val+1<n+1) →
      (∀ a : Fin (n+1), (i-growingDensityPathOffset r.val a).natAbs≤mMean+mCov+1 →
        ∀ x∈good, |x a|≤η) →
      (∀ a : Fin (n+1), (i-growingDensityPathOffset r.val a).natAbs<mMean+mCov+1 →
        ∀ x∈good, |growingDensityPinnedMarginalScore k r q a x|≤B) →
      (∀ a : Fin (n+1), (i-growingDensityPathOffset r.val a).natAbs<mMean →
        ∀ x∈good, |growingDensityPinnedMarginalScore k r q a x-b (growingDensityPathOffset r.val a)|≤L*p) →
      (∀ u v, (i-u).natAbs≤mMean → (i-v).natAbs≤mMean →
        |growingDensityClippedSecondMoment μ W Y u v-growingDensityHessianGreen q (u-v)|≤Ccov*p) ∧
      |growingDensityClippedMean μ W Y i-(∑' j,growingDensityHessianGreen q (i-j)*b j)|≤Cmean*p := by
  obtain ⟨C,hC,hEst⟩ := exists_growingDensityPinnedClipped_moment_errors
  let S := 2*((2:ℝ)^(1/8:ℝ))*K
  let Ccov := (72/δ^2)*(C*S^3+B*S+(13+2*23)*L+11/3)
  let Cmean := (72/δ^2)*(C*S^3+L+(6+23+M)*L+Ccov/9+4/3+M)
  have hS : 0≤S := by unfold S; positivity
  have hCov : 0≤Ccov := by unfold Ccov; positivity
  have hMean : 0≤Cmean := by unfold Cmean; positivity
  refine ⟨Ccov,hCov,Cmean,hMean,?_⟩
  intro n k r q hq hWide i mCov mMean b hb good hGood W η p μ Y hη₁ hCovPad hMeanPad
    hBad hInterior hSmall hPrefGood hPrefMean
  have hq₀ := hq.1
  have hq₁ : q≤1 := hq.2.trans (by linarith)
  have hw : 1≤W := by unfold W; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hη : 0≤η := by unfold η; positivity
  have hσ : 0≤L*p := by unfold p; positivity
  let A := 20+3*q*W
  have hA : 0≤A := by unfold A; positivity
  have hA' : A≤23*W := by
    unfold A
    nlinarith [mul_le_mul_of_nonneg_right hq₁ (show 0≤W by positivity)]
  have h := hEst k r hδ hδ₁ hq hWide hη hη₁ hB hσ hM i mCov mMean b hb good hGood
    hInterior hSmall hPrefGood hPrefMean
  have hRate := growingDensityClippedMoment_errorBudgets_le (W:=W) (K:=K) (C:=C) (A:=A)
    (B:=B) (M:=M) hδ hδ₁ hw hK hC hA (by norm_num : (0:ℝ)≤23) hB hM hL
    hA' hBad (le_refl (L*p)) hCovPad hMeanPad
  exact ⟨fun u v hu hv ↦ (h.1 u v hu hv).trans hRate.1,h.2.trans hRate.2⟩

theorem growingDensityIncrementTilt_eq_incident_localTilt {n : ℕ} (r : Fin (n+1))
    (l s : Fin n) (hl : l.succ=r) (hs : s.castSucc=r) (q : ℝ) (y : Fin n→ℝ) :
    growingDensityIncrementTilt r q y=growingDensityLocalTilt q (y l) (y s) 1 := by
  have hLeft : openPathVertexLeft y r=Real.exp (-y l) := hl ▸ openPathVertexLeft_succ y l
  have hRight : openPathVertexRight y r=Real.exp (y s) := hs ▸ openPathVertexRight_castSucc y s
  simp only [growingDensityIncrementTilt,growingDensityLocalTilt,openPathVertexRatio,
    hLeft,hRight,mul_one]

end NHBandPoisson
