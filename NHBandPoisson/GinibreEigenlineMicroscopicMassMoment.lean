module

public import NHBandPoisson.GinibreEigenlineWindowMassMoment
public import NHBandPoisson.UnfoldedDiskGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! On a fixed unfolded disk the expected sum of the eigenline
block-mass deviations has the same scale as at a fixed bulk point. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem volume_ginibreMicroscopicDisk_mul_dimension (a : ℂ) {R N : ℝ} (hR : 0≤R) (hN : 0<N) :
    volume (closedBall a (R/Real.sqrt N))*ENNReal.ofReal N=ENNReal.ofReal (Real.pi*R^2) := by
  have hr : 0≤R/Real.sqrt N := div_nonneg hR (Real.sqrt_nonneg N)
  have hA : (R/Real.sqrt N)^2*Real.pi*N=Real.pi*R^2 := by
    rw [div_pow,Real.sq_sqrt hN.le]
    field_simp
  rw [Complex.volume_closedBall,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) Real.pi_pos.le),hA]

set_option maxHeartbeats 5800000 in
theorem exists_lintegral_ginibreMicroscopicDiskEigenlineMassMoment_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ {a : ℂ},a∈bulk δ → ∀ {R : ℝ},0≤R →
      let W := 1+n
      let N := W*(l+1)
      R/Real.sqrt (N:ℝ)≤δ/8 →
      let B := closedBall a (R/Real.sqrt (N:ℝ))
      let f (p : EigenpairMark W (l+1)) :=
        B.indicator (fun _ ↦ ENNReal.ofReal (ginibreEigenlineBlockMassDeviation p.2^m)) p.1
      let D := ENNReal.ofReal (Real.pi*R^2)*(C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m))
      (∫⁻ p,f p ∂rightEigenpairCountingMeasure W (l+1))≤D ∧
      (∫⁻ p,f p ∂leftEigenpairCountingMeasure W (l+1))≤D := by
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_lintegral_ginibreBulkWindowEigenlineMassMoment_le
    (show 0<δ/2 by positivity) (show δ/2≤1 by linarith) m
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hRatio a ha R hR W N hSize B f D
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by unfold W; omega) l.succ_pos)
  have hB : B⊆bulk (δ/2) := by
    simpa only [B,zero_div,add_zero] using
      (unfolded_closedBall_subset_bulk hδ hδ' (Real.sqrt_pos.mpr hN) (u:=0) ha (by simpa using hSize))
  have h := H hL hW hRatio B isClosed_closedBall.measurableSet hB
  dsimp only at h
  rw [volume_ginibreMicroscopicDisk_mul_dimension a hR hN] at h
  exact h

end NHBandPoisson
