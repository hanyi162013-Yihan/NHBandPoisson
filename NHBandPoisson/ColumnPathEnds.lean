module

public import NHBandPoisson.ColumnPathDisk

/-! Compare the spectral column on the active part of a path with the
full density. A weighted square inequality yields the square-root loss
from restoring the end blocks. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

/-- Per-site density of the restricted spectral column averaged over a disk. -/
def pathColumnMean (W : ℕ) (I : Finset (Fin n)) (z : ℂ) (r : ℝ) :=
  (pathColumnDisk W I z r).toReal / (((W * n : ℕ) : ℝ) * (Real.pi * r ^ 2))

theorem pathColumnMean_full (hW : 0 < W) (hn : 0 < n) (z : ℂ) (r : ℝ) :
    pathColumnMean W (Finset.univ : Finset (Fin n)) z r =
      densityBallMean (fun w ↦ (finiteOpenDensity W n w).toReal) z r := by
  have hN : ((W * n : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pathColumnMean,pathColumnDisk_full hW hn,densityBallMean,mul_div_mul_left _ _ hN]

theorem pathColumnMean_le (hW : 0 < W) (hn : 0 < n) (I : Finset (Fin n))
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    pathColumnMean W I z r ≤ (3 / Real.pi * (I.card : ℝ) ^ 2) * ((W : ℝ) / n) := by
  have h := ENNReal.toReal_le_of_le_ofReal (by positivity) (pathColumnDisk_le hW I z hr)
  unfold pathColumnMean
  apply (div_le_iff₀ (by positivity)).mpr
  refine h.trans_eq ?_
  rw [Nat.cast_mul]
  field_simp

private theorem column_trace_defect (a b : ℂ) (hab : a + b = 1) {s : ℝ} (hs : 0 < s) :
    |1 - ‖a‖ ^ 2| ≤ s + (1 + 1 / s) * ‖b‖ ^ 2 := by
  have hd : |1 - ‖a‖| ≤ ‖b‖ := by
    simpa [show (1 : ℂ) - a = b by rw [← hab]; ring] using abs_norm_sub_norm_le (1 : ℂ) a
  have ha : ‖a‖ ≤ 1 + ‖b‖ := by linarith [(abs_le.mp hd).1]
  have hYoung : 2 * ‖b‖ ≤ s + 1 / s * ‖b‖ ^ 2 := by
    rw [one_div, inv_mul_eq_div]
    field_simp
    nlinarith [sq_nonneg (s - ‖b‖)]
  calc
    _ = |1 - ‖a‖| * (1 + ‖a‖) := by
      rw [← abs_of_nonneg (show 0 ≤ 1 + ‖a‖ by positivity), ← abs_mul]
      ring_nf
    _ ≤ ‖b‖ * (1 + (1 + ‖b‖)) := mul_le_mul hd (by linarith) (by positivity) (norm_nonneg _)
    _ ≤ _ := by linarith

theorem pathColumnDisk_difference (hW : 0 < W) (I : Finset (Fin n))
    (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |(pathColumnDisk W (Finset.univ : Finset (Fin n)) z r).toReal -
      (pathColumnDisk W I z r).toReal| ≤
    s * (pathColumnDisk W (Finset.univ : Finset (Fin n)) z r).toReal +
      (1 + 1 / s) * (pathColumnDisk W Iᶜ z r).toReal := by
  let μ := (openSpectralCountingLaw W n).restrict (openSpectralDiskEvent z r)
  let f (J : Finset (Fin n)) (p : OpenSpectralSample W n) := ‖pathColumnTrace J p‖ ^ 2
  have hint (J : Finset (Fin n)) : Integrable (f J) μ := pathColumn_integrable hW J z hr
  have hi := ((hint Finset.univ).const_mul s).add ((hint Iᶜ).const_mul (1 + 1 / s))
  simp only [pathColumnDisk_toReal hW _ z hr]
  change |(∫ p, f Finset.univ p ∂μ) - ∫ p, f I p ∂μ| ≤
    s * (∫ p, f Finset.univ p ∂μ) + (1 + 1 / s) * ∫ p, f Iᶜ p ∂μ
  rw [← integral_sub (hint _) (hint _),← Real.norm_eq_abs,
    ← integral_const_mul,← integral_const_mul,← integral_add
      ((hint _).const_mul _) ((hint _).const_mul _)]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_of_ae (ae_pathColumn_regular (n := n) hW)] with p hp
  have ht : pathColumnTrace Finset.univ p = 1 := by
    simpa [show pathColumnTrace ∅ p = 0 by simp [pathColumnTrace]] using
      pathColumnTrace_compl Finset.univ p hp.1
  simpa only [Pi.add_apply,f,ht,norm_one,one_pow,mul_one,Real.norm_eq_abs] using
    column_trace_defect _ _ (pathColumnTrace_compl I p hp.1) hs

theorem pathColumnMean_difference (hW : 0 < W) (hn : W ≤ n) (I : Finset (Fin n))
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    let D := densityBallMean (fun w ↦ (finiteOpenDensity W n w).toReal) z r
    |D - pathColumnMean W I z r| ≤
      (D + 2 * (3 / Real.pi * (Iᶜ.card : ℝ) ^ 2)) * Real.sqrt ((W : ℝ) / n) := by
  intro D
  let s := Real.sqrt ((W : ℝ) / n)
  let V := ((W * n : ℕ) : ℝ) * (Real.pi * r ^ 2)
  let K := 3 / Real.pi * (Iᶜ.card : ℝ) ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hn' := hW.trans_le hn
  have hV : 0 < V := by unfold V; positivity
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := by
    unfold s
    exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hn))
  have hI : pathColumnMean W Iᶜ z r ≤ K * s ^ 2 := by
    rw [show s ^ 2 = (W : ℝ) / n from Real.sq_sqrt (by positivity)]
    exact pathColumnMean_le hW hn' Iᶜ z hr
  calc
    _ ≤ s * D + (1 + 1 / s) * pathColumnMean W Iᶜ z r := by
      have he : D = pathColumnMean W (Finset.univ : Finset (Fin n)) z r :=
        (pathColumnMean_full hW hn' z r).symm
      rw [he]
      unfold pathColumnMean
      rw [← sub_div,abs_div,abs_of_pos hV,← mul_div_assoc,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (pathColumnDisk_difference hW I z hr hs) hV.le
    _ ≤ s * D + (1 + 1 / s) * (K * s ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hI (by positivity))
    _ = s * D + K * (s ^ 2 + s) := by field_simp
    _ ≤ _ := by
      change _ ≤ (D + 2 * K) * s
      nlinarith only [mul_nonneg hK (show 0 ≤ s - s ^ 2 by nlinarith)]

end NHBandPoisson
