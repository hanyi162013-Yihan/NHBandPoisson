module

public import NHBandPoisson.QuadraticRingPrefixCovariance
public import NHBandPoisson.UnitIntervalBridgeCovarianceIntegral

/-! Prefix covariances at the diffusive scale converge to the
Brownian bridge covariance with the flat-energy variance coefficient. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem tendsto_scaled_covariance_quadraticRingPrefix {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (j k : ∀ n, Fin (L n)) {s t : ℝ}
    (hj : Tendsto (fun n ↦ ((j n).val : ℝ)/(L n : ℝ)) atTop (𝓝 s))
    (hk : Tendsto (fun n ↦ ((k n).val : ℝ)/(L n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n ↦ W n/(L n : ℝ) *
       cov[quadraticRingPrefix (j n),quadraticRingPrefix (k n);quadraticRingReferenceGaussian q (W n) (L n)])
      atTop (𝓝 (unitIntervalBridgeCovarianceKernel s t/(2*(1-q)/3))) := by
  let a := 2*(1-q)/3
  let b := (2*q-1)/9
  let C := 2 * |b| / (a*(2*δ/9))
  let J (n : ℕ) := ((j n).val : ℝ)/(L n : ℝ)
  let K (n : ℕ) := ((k n).val : ℝ)/(L n : ℝ)
  let P (n : ℕ) := unitIntervalBridgeCovarianceKernel (J n) (K n)/a
  let U (n : ℕ) := W n/(L n : ℝ) *
    cov[quadraticRingPrefix (j n),quadraticRingPrefix (k n);quadraticRingReferenceGaussian q (W n) (L n)]
  have ha : 0 < a := by unfold a; linarith
  have hLp (n : ℕ) : 0 < (L n : ℝ) := Nat.cast_pos.mpr (j n).pos
  have hP : Tendsto P atTop (𝓝 (unitIntervalBridgeCovarianceKernel s t/a)) :=
    ((hj.min hk).sub (hj.mul hk)).div_const a
  have hL' : Tendsto (fun n ↦ (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hRate : Tendsto (fun n ↦ C/(L n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hL').const_mul C
  have hBound (n : ℕ) : |U n-P n| ≤ C/(L n : ℝ) := by
    let m : ℝ := L n
    let u : ℝ := (j n).val
    let v : ℝ := (k n).val
    let D := min u v-u*v/m
    let c := cov[quadraticRingPrefix (j n),quadraticRingPrefix (k n);
      quadraticRingReferenceGaussian q (W n) (L n)]
    have hm : 0 < m := hLp n
    have h : |c-D/(W n*a)| ≤ 2 * |b| / (W n*a*(2*δ/9)) :=
      abs_covariance_quadraticRingPrefix_sub_bridgeKernel hq hδ hδ' hBulk (hW n) (j n) (k n)
    have hP' : P n = D/(m*a) := by
      change (min (u/m) (v/m)-(u/m)*(v/m))/a = _
      rw [min_div_div_right hm.le]
      unfold D
      field_simp
    rw [hP']
    change |W n/m*c-D/(m*a)| ≤ C/m
    rw [show W n/m*c-D/(m*a) = (W n/m)*(c-D/(W n*a)) by
      field_simp [(hW n).ne',hm.ne',ha.ne']]
    rw [abs_mul,abs_of_pos (div_pos (hW n) hm)]
    refine (mul_le_mul_of_nonneg_left h (div_nonneg (hW n).le hm.le)).trans_eq ?_
    unfold C
    field_simp [(hW n).ne',hm.ne',ha.ne']
  have hN : Tendsto (fun n ↦ -(C/(L n : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hRate.neg
  have hE : Tendsto (fun n ↦ U n-P n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hN hRate
      (Eventually.of_forall fun n ↦ (abs_le.mp (hBound n)).1)
      (Eventually.of_forall fun n ↦ (abs_le.mp (hBound n)).2)
  simpa only [sub_add_cancel,zero_add,U,a] using hE.add hP

end NHBandPoisson
