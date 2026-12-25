module

public import NHBandPoisson.CrossoverScalarPairLagMoments

/-! The deterministic mean of the reference pair average has
a fixed-integer-lag limit and a uniform bound for all cyclic lags. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]

theorem crossoverScalarFilterLagCovariance_eq_fin_sum (w : ℕ → ℝ) (k : ℕ) :
    crossoverScalarFilterLagCovariance L w k=
      ∑ i : Fin L, w i.val*w (i+Fin.ofNat L k).val := by
  have h (i : Fin L) : (i+Fin.ofNat L k).val=(i.val+k)%L := by
    rw [Fin.val_add,Fin.val_ofNat]
    exact Nat.add_mod_mod _ _ _
  simp only [h,crossoverScalarFilterLagCovariance]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ w i*w ((i+k)%L)) L).symm

theorem crossoverScalarFilterLagCovariance_intCast (w : ℕ → ℝ) (k : ℤ) :
    crossoverScalarFilterLagCovariance L w (Int.cast k : Fin L).val=
      crossoverScalarFilterLagCovariance L w k.natAbs := by
  have hFin (d : Fin L) : Fin.ofNat L d.val=d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
  rw [crossoverScalarFilterLagCovariance_eq_fin_sum,crossoverScalarFilterLagCovariance_eq_fin_sum,hFin]
  cases k with
  | ofNat k => rfl
  | negSucc k =>
    change (∑ i : Fin L, w i.val*w (i+ -Fin.ofNat L (k+1)).val)=
      ∑ i : Fin L, w i.val*w (i+Fin.ofNat L (k+1)).val
    let d := Fin.ofNat L (k+1)
    rw [← Equiv.sum_comp (Equiv.addRight d) (fun i : Fin L ↦ w i.val*w (i+ -d).val)]
    simp only [Equiv.coe_addRight,add_assoc,add_neg_cancel,add_zero,mul_comm]
    rfl

theorem abs_crossoverScalarFilterLagCovariance_le (w : ℕ → ℝ) (d : ℕ) :
    |crossoverScalarFilterLagCovariance L w d|≤(∑ j ∈ Finset.range L, |w j|)^2 := by
  let A := ∑ j ∈ Finset.range L, |w j|
  have hA (j : ℕ) (hj : j<L) : |w j|≤A :=
    Finset.single_le_sum (f:=fun i ↦ |w i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hj)
  unfold crossoverScalarFilterLagCovariance
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  refine (Finset.sum_le_sum (g:=fun j ↦ |w j| * A) (fun j _ ↦ ?_)).trans_eq ?_
  · exact mul_le_mul_of_nonneg_left (hA _ (Nat.mod_lt _ (NeZero.pos L))) (abs_nonneg _)
  · rw [← Finset.sum_mul]
    exact (pow_two A).symm

def crossoverScalarPairLagAverageLimit (q τ : ℝ) (k : ℤ) (s t : Bool) : ℝ :=
  if s=t then τ*((crossoverScalarARParameter q)^k.natAbs*crossoverScalarInfiniteVariance q) else 0

theorem tendsto_crossoverScalarPairLagAverageMean
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (k : ℤ) (s t : Bool) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    Tendsto (fun n ↦ crossoverScalarPairLagAverageMean (w n) (W n) (Int.cast k:Fin (L n)) s t)
      atTop (𝓝 (crossoverScalarPairLagAverageLimit q₀ τ k s t)) := by
  intro L w
  by_cases h : s=t
  · simp only [crossoverScalarPairLagAverageMean,crossoverScalarPairLagAverageLimit,ite_eq_left h,
      crossoverScalarFilterLagCovariance_intCast]
    exact hAspect.mul (tendsto_crossoverScalarAR_pinned_lag_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl k.natAbs)
  · simpa only [crossoverScalarPairLagAverageMean,crossoverScalarPairLagAverageLimit,ite_eq_right h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))

theorem abs_crossoverScalarPairLagAverageMean_le (w : ℕ → ℝ) (W : ℝ) (d : Fin L) (s t : Bool) :
    |crossoverScalarPairLagAverageMean w W d s t|≤|((L:ℝ)/W)| *(∑ j ∈ Finset.range L, |w j|)^2 := by
  unfold crossoverScalarPairLagAverageMean
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_crossoverScalarFilterLagCovariance_le w d.val) (abs_nonneg _)
  · rw [abs_zero]
    positivity

end NHBandPoisson
