module

public import NHBandPoisson.GinibreEigenlineWindowHermitianMoment

/-! The Hermitian form moment estimate on a fixed microscopic
disk is uniform in the deterministic bulk center. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 4500000 in
theorem exists_lintegral_ginibreMicroscopicDiskEigenlineHermitianMoment_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (r : ℕ) :
    let p := 2*(r+1)
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ {a : ℂ},a∈bulk δ → ∀ {R : ℝ},0≤R →
      ∀ (A : BandMatrix (1+n) (l+1)),A.IsHermitian → ‖A‖≤1 →
      let W := 1+n
      let N := W*(l+1)
      R/Real.sqrt (N:ℝ)≤δ/8 →
      let B := closedBall a (R/Real.sqrt (N:ℝ))
      let f (x : EigenpairMark W (l+1)) :=
        B.indicator (fun _ ↦ ENNReal.ofReal (|ginibreEigenlineHermitianForm A x.2-A.trace.re/(N:ℝ)|^p)) x.1
      let D := ENNReal.ofReal (Real.pi*R^2)*(C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^p))
      (∫⁻ x,f x ∂rightEigenpairCountingMeasure W (l+1))≤D ∧
      (∫⁻ x,f x ∂leftEigenpairCountingMeasure W (l+1))≤D := by
  intro p
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_lintegral_ginibreBulkWindowEigenlineHermitianMoment_le
    (show 0<δ/2 by positivity) (show δ/2≤1 by linarith) r
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hRatio a ha R hR A hA hContract W N hSize B f D
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by unfold W; omega) l.succ_pos)
  have hB : B⊆bulk (δ/2) := by
    simpa only [B,zero_div,add_zero] using
      (unfolded_closedBall_subset_bulk hδ hδ' (Real.sqrt_pos.mpr hN) (u:=0) ha (by simpa using hSize))
  have h := H hL hW hRatio B isClosed_closedBall.measurableSet hB A hA hContract
  dsimp only at h
  rw [volume_ginibreMicroscopicDisk_mul_dimension a hR hN] at h
  exact h

end NHBandPoisson
