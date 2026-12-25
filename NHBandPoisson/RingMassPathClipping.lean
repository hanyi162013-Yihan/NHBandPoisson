module

public import NHBandPoisson.RingScaledMassReadoutStability

/-! Pointwise clipping gives a uniform bound on the perturbation of
a normalized mass profile without assuming a bound on the raw path. -/

@[expose] public noncomputable section

open scoped BigOperators NNReal

namespace NHBandPoisson

def clipRingMassPath (B : ℝ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ min (f t) B,f.continuous.min continuous_const⟩

theorem clipRingMassPath_eq_self {B : ℝ} {f : C(unitInterval, ℝ)}
    (hf : ‖f‖ ≤ B) : clipRingMassPath B f = f := by
  ext t
  change min (f t) B = f t
  exact min_eq_left ((le_abs_self _).trans ((by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm t : |f t| ≤ ‖f‖).trans hf))

theorem lipschitzWith_clipRingMassPath (B : ℝ) : LipschitzWith 1 (clipRingMassPath B) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖min (f t) B-min (g t) B‖ ≤ ‖f-g‖
  rw [Real.norm_eq_abs]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),← Real.norm_eq_abs]
  exact (f-g).norm_coe_le_norm t

theorem norm_clipped_ringScaledBlockMassReadout_sub_le {L : ℕ} (hL : 0 < L)
    {W : ℝ} (hW : 0 < W) (x y : RingIncrements L) {B : ℝ} (hB : 0 ≤ B) :
    ‖clipRingMassPath B (ringScaledBlockMassReadout L W x)-
      clipRingMassPath B (ringScaledBlockMassReadout L W y)‖ ≤
      (Real.exp (2*(∑ i, |x.val i-y.val i|))-1)*B := by
  have h₀ : 0 ≤ 2*(∑ i, |x.val i-y.val i|) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h₀)) hB)).mpr
  intro t
  rw [Real.norm_eq_abs]
  exact abs_clipped_ringScaledBlockMassReadout_sub_le hL hW x y t hB

end NHBandPoisson
