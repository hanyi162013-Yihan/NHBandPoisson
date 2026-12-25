module

public import NHBandPoisson.NonnegativeTsumConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform higher weighted moment upgrades convergence in absolute
sum to convergence with any smaller power of the weight. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tsum_rpow_mul_abs_sub_of_uniform_rpow_bound
    {I : Type*} {f : ℕ → I → ℝ} {g u : I → ℝ}
    (hf : ∀ n i, 0 ≤ f n i) (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, 0 ≤ u i)
    (hfS : ∀ n, Summable (f n)) (hgS : Summable g)
    (hPoint : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i)))
    (hL1 : Tendsto (fun n ↦ ∑' i, |f n i-g i|) atTop (𝓝 0))
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) {B : ℝ}
    (hHigher : ∀ᶠ n in atTop, Summable (fun i ↦ (u i)^q*f n i) ∧
      (∑' i, (u i)^q*f n i) ≤ B) :
    Tendsto (fun n ↦ ∑' i, (u i)^p*|f n i-g i|) atTop (𝓝 0) := by
  have hGFin (s : Finset I) : (∑ i ∈ s, (u i)^q*g i) ≤ B := by
    apply le_of_tendsto (tendsto_finsetSum s fun i _ ↦ (hPoint i).const_mul ((u i)^q))
    filter_upwards [hHigher] with n hn
    exact (hn.1.sum_le_tsum s (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hu i) _) (hf n i))).trans hn.2
  have hGS : Summable (fun i ↦ (u i)^q*g i) :=
    summable_of_sum_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hu i) _) (hg i)) hGFin
  have hGB : (∑' i, (u i)^q*g i) ≤ B := hGS.tsum_le_of_sum_le hGFin
  have hPos (n : ℕ) (i : I) : 0 ≤ (u i)^p*|f n i-g i| :=
    mul_nonneg (Real.rpow_nonneg (hu i) _) (abs_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have hT : Tendsto (fun R : ℝ ↦ R^(p-q)*(2*B)) atTop (𝓝 0) := by
    simpa only [neg_sub,zero_mul] using (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).mul_const (2*B)
  obtain ⟨R,hR,hSmall⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hT.eventually (Iio_mem_nhds hε'))).exists
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hL' : Tendsto (fun n ↦ R^p*(∑' i, |f n i-g i|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hL1.const_mul (R^p)
  have hL := hL'.eventually (Iio_mem_nhds hε')
  filter_upwards [hHigher,hL] with n hn hn'
  let X (i : I) := |f n i-g i|
  let Y (i : I) := (u i)^q*f n i+(u i)^q*g i
  let G (i : I) := R^p*X i+R^(p-q)*Y i
  have hX (i : I) : X i ≤ f n i+g i :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf n i),abs_of_nonneg (hg i)])
  have hXS : Summable X := ((hfS n).add hgS).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hX
  have hYS : Summable Y := hn.1.add hGS
  have hS : Summable G := (hXS.mul_left _).add (hYS.mul_left _)
  have hLe (i : I) : (u i)^p*X i ≤ G i := by
    have hY₀ : 0 ≤ Y i := by
      dsimp [Y]
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg (hu i) _) (hf n i))
        (mul_nonneg (Real.rpow_nonneg (hu i) _) (hg i))
    by_cases hi : u i ≤ R
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hu i) hi hp) (abs_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hR₀.le _) hY₀))
    have hi' : R < u i := lt_of_not_ge hi
    have hu' : 0 < u i := hR₀.trans hi'
    have he : (u i)^q*X i ≤ Y i := by
      unfold Y
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hX i) (Real.rpow_nonneg (hu i) _)
    have hPow : (u i)^p = (u i)^(p-q)*(u i)^q := by
      rw [← Real.rpow_add hu',sub_add_cancel]
    calc
      _ = (u i)^(p-q)*((u i)^q*X i) := by rw [hPow,mul_assoc]
      _ ≤ (u i)^(p-q)*Y i := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (hu i) _)
      _ ≤ R^(p-q)*Y i := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR₀ hi'.le (sub_nonpos.mpr hpq.le)) hY₀
      _ ≤ G i := le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hR₀.le _) (abs_nonneg _))
  have hIS : Summable (fun i ↦ (u i)^p*X i) := hS.of_nonneg_of_le (hPos n) hLe
  have hSumLe : (∑' i, G i) ≤ R^p*(∑' i, X i)+R^(p-q)*(2*B) := by
    unfold G
    rw [(hXS.mul_left _).tsum_add (hYS.mul_left _),tsum_mul_left,tsum_mul_left]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR₀.le _)
    rw [show (∑' i, Y i) = _ from hn.1.tsum_add hGS]
    linarith only [hn.2,hGB]
  change R^p*(∑' i, X i) < ε/2 at hn'
  change R^(p-q)*(2*B) < ε/2 at hSmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg (hPos n))]
  exact (hIS.tsum_le_tsum hLe hS).trans_lt (hSumLe.trans_lt (by linarith only [hn',hSmall]))

end NHBandPoisson
