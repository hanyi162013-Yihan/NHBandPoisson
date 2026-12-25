module

public import NHBandPoisson.Delocalization
public import NHBandPoisson.ScaledSpectralDiskCount

/-! Bulk containment for the disks used to unfold the point process. -/

@[expose] public section

open Metric Set

namespace NHBandPoisson

theorem unfolded_closedBall_subset_bulk {δ s r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hs : 0 < s) {z u : ℂ} (hz : z ∈ bulk δ)
    (hr : (‖u‖+r)/s≤δ/8) :
    closedBall (z+u/(s:ℂ)) (r/s) ⊆ bulk (δ/2) := by
  intro w hw
  have hz' : ‖z‖^2≤1-δ := hz
  have hZ : ‖z‖≤1 := (sq_le_sq₀ (norm_nonneg z) zero_le_one).mp (by nlinarith)
  have hw' : ‖w-(z+u/(s:ℂ))‖ ≤ r/s := by
    simpa only [mem_closedBall,dist_eq_norm] using hw
  have hDiff : ‖w-z‖ ≤ δ/8 := by
    calc
      _ = ‖(w-(z+u/(s:ℂ))) + u/(s:ℂ)‖ := by
        congr 1
        ring
      _ ≤ ‖w-(z+u/(s:ℂ))‖ + ‖u/(s:ℂ)‖ := norm_add_le _ _
      _ ≤ r/s + ‖u‖/s := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
        exact add_le_add hw' le_rfl
      _ = (‖u‖+r)/s := by rw [add_comm,add_div]
      _ ≤ _ := hr
  have hW : ‖w‖ ≤ ‖z‖+δ/8 := by have h := norm_sub_norm_le w z; linarith
  have hWS : ‖w‖^2≤(‖z‖+δ/8)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hW 2
  change ‖w‖^2≤1-δ/2
  nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ'),
    mul_nonneg hδ.le (sub_nonneg.mpr hZ)]

end NHBandPoisson
