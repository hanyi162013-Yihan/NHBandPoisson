module

public import NHBandPoisson.CrossoverCompactBridgeBlockKnots

/-! Positive block fractions can be realized on every sufficiently
fine lattice. Their durations and their cumulative knot times have
the prescribed limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem abs_div_crossoverRoundedBlock_sub_le (L : ℕ) (hL : 0<L)
    {s : ℝ} (hs : 0≤s) :
    |((max 1 ⌊(L:ℝ)*s⌋₊:ℕ):ℝ)/L-s|≤(L:ℝ)⁻¹ := by
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  let u := (L:ℝ)*s
  let b : ℕ := max 1 ⌊u⌋₊
  have hu : 0≤u := mul_nonneg hL'.le hs
  have hlo : u-1≤(b:ℝ) := by
    have h := Nat.lt_floor_add_one u
    have h' : (⌊u⌋₊:ℝ)≤(b:ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith only [h,h']
  have hhi : (b:ℝ)≤u+1 := by
    change ((max 1 ⌊u⌋₊:ℕ):ℝ)≤u+1
    push_cast
    exact max_le (by linarith only [hu]) ((Nat.floor_le hu).trans (le_add_of_nonneg_right zero_le_one))
  change |(b:ℝ)/L-s|≤(L:ℝ)⁻¹
  rw [← one_div,abs_sub_le_iff]
  constructor
  · apply (le_div_iff₀ hL').mpr
    rw [sub_mul,div_mul_cancel₀ _ hL'.ne']
    unfold u at hhi
    linarith only [hhi]
  · apply (le_div_iff₀ hL').mpr
    rw [sub_mul,div_mul_cancel₀ _ hL'.ne']
    unfold u at hlo
    linarith only [hlo]

private theorem tendsto_crossoverRoundedBlock_fraction (l : ℕ→ℕ)
    (hL : Tendsto l atTop atTop) {s : ℝ} (hs : 0≤s) :
    Tendsto (fun n ↦ ((max 1 ⌊(l n+1:ℝ)*s⌋₊:ℕ):ℝ)/(l n+1)) atTop (𝓝 s) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hCast : Tendsto (fun n ↦ (l n+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hL)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_inv_atTop_zero.comp hCast)
  rw [Real.dist_eq]
  simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one] using abs_div_crossoverRoundedBlock_sub_le (l n+1) (Nat.succ_pos _) hs

set_option maxHeartbeats 5300000 in
theorem exists_crossoverCompactBridgeScheduleMesh (m : ℕ) (s : Fin m→ℝ)
    (hs : ∀ i,0<s i) (hsum : (∑ i,s i)<1)
    (l : ℕ→ℕ) (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    {T : ℝ} (hT : 0<T) (hStep : Tendsto τ atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*τ n) atTop (𝓝 T)) :
    ∃ (d : ℕ→Fin m→ℕ) (r : ℕ→ℕ),
      (∀ n i,0<d n i) ∧ (∀ᶠ n in atTop,(∑ i,d n i)+r n=l n) ∧
      Tendsto (fun n i ↦ (d n i:ℝ)/(l n+1)) atTop (𝓝 s) ∧
      Tendsto (fun n i ↦ (d n i:ℝ)*τ n) atTop (𝓝 fun i ↦ s i*T) ∧
      Tendsto (fun n ↦ (r n+1:ℝ)*τ n) atTop (𝓝 ((1-∑ i,s i)*T)) := by
  let d (n : ℕ) (i : Fin m) := max 1 ⌊(l n+1:ℝ)*s i⌋₊
  let D (n : ℕ) := ∑ i,d n i
  let r (n : ℕ) := l n-D n
  have hd (n : ℕ) (i : Fin m) : 0<d n i := (Nat.one_pos).trans_le (le_max_left _ _)
  have hl : Tendsto l atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    have hM : 0<T/(2*(M+1:ℝ)) := div_pos hT (by positivity)
    filter_upwards [hTime.eventually (lt_mem_nhds (show T/2<T by linarith)),
      hStep.eventually (gt_mem_nhds hM)] with n hn ht
    by_contra! h
    have hn' : (l n+1:ℝ)≤M+1 := add_le_add (Nat.cast_le.mpr h.le) le_rfl
    have hx : (l n+1:ℝ)*τ n≤(M+1:ℝ)*τ n := mul_le_mul_of_nonneg_right hn' (hτ n).le
    have hy := mul_lt_mul_of_pos_left ht (show 0<(M+1:ℝ) by positivity)
    have hEq : (M+1:ℝ)*(T/(2*(M+1:ℝ)))=T/2 := by field_simp
    rw [hEq] at hy
    exact (not_lt_of_ge (hx.trans hy.le)) hn
  have hfrac (i : Fin m) : Tendsto (fun n ↦ (d n i:ℝ)/(l n+1)) atTop (𝓝 (s i)) :=
    tendsto_crossoverRoundedBlock_fraction l hl (hs i).le
  have hD : Tendsto (fun n ↦ (D n:ℝ)/(l n+1)) atTop (𝓝 (∑ i,s i)) := by
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ hfrac i).congr fun n ↦ ?_
    simp only [D,Nat.cast_sum,Finset.sum_div]
  have hDim : ∀ᶠ n in atTop,D n≤l n := by
    refine (hD.eventually (gt_mem_nhds hsum)).mono fun n hn ↦ ?_
    have h : (D n:ℝ)<l n+1 := (div_lt_one (by positivity)).mp hn
    have h' : D n<l n+1 := by exact_mod_cast h
    omega
  have hRest : ∀ᶠ n in atTop,D n+r n=l n := hDim.mono (fun n hn ↦ Nat.add_sub_of_le hn)
  have hDuration (i : Fin m) : Tendsto (fun n ↦ (d n i:ℝ)*τ n) atTop (𝓝 (s i*T)) := by
    refine ((hfrac i).mul hTime).congr fun n ↦ ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hRestFrac : Tendsto (fun n ↦ (r n+1:ℝ)/(l n+1)) atTop (𝓝 (1-∑ i,s i)) := by
    refine (tendsto_const_nhds.sub hD).congr' (hDim.mono fun n hn ↦ ?_)
    change 1-(D n:ℝ)/(l n+1)=(↑(l n-D n)+1)/(l n+1)
    rw [Nat.cast_sub hn]
    field_simp
    ring
  refine ⟨d,r,hd,hRest,tendsto_pi_nhds.mpr hfrac,tendsto_pi_nhds.mpr hDuration,?_⟩
  refine (hRestFrac.mul hTime).congr fun n ↦ ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end NHBandPoisson
