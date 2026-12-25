module

public import NHBandPoisson.CrossoverCompactCubicTruncationRange

/-! The cutoff error envelope tends to the square root of the omitted
diffusion time. A prefix occupying more than a third of the ring
leaves the omitted arc inside a uniformly dominated bridge window. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossoverCompactCubicTruncationRange_div (L : ℕ→ℕ)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ (crossoverCompactCubicTruncationRange (L n):ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
  let N n := crossoverCompactCubicTruncationRange (L n)
  have hN₂ : Tendsto (fun n ↦ (N n:ℝ)^2/(L n:ℝ)) atTop (𝓝 0) :=
    tendsto_crossoverCompactCubicTruncationRange_sq_div L hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN₂
    (Eventually.of_forall (fun _ ↦ by positivity)) (Eventually.of_forall fun n ↦ ?_)
  have h : (N n:ℝ)≤(N n:ℝ)^2 := by
    by_cases hN₀ : N n=0
    · simp only [hN₀,Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0),le_refl]
    · have h₁ : (1:ℝ)≤N n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN₀)
      calc
        (N n:ℝ) = (N n:ℝ)*1 := (mul_one _).symm
        _ ≤ (N n:ℝ)*(N n:ℝ) := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
        _ = (N n:ℝ)^2 := (pow_two _).symm
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

set_option maxHeartbeats 14000000 in
theorem tendsto_crossoverCompactCubicPrefixErrorEnvelope
    (L m : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hm : ∀ n,m n≤L n)
    (t : ℕ→ℝ) {T θ : ℝ} (hT : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T))
    (hθ : Tendsto (fun n ↦ (m n:ℝ)/(L n:ℝ)) atTop (𝓝 θ))
    {r : ℝ} (hr₀ : 0≤r) (hr : r<1) :
    let N n := crossoverCompactCubicTruncationRange (L n)
    let len n := L n-m n+2*N n
    Tendsto (fun n ↦ (L n:ℝ)*r^(N n)+Real.sqrt (((len n:ℝ)+(N n:ℝ)^2)*t n))
      atTop (𝓝 (Real.sqrt ((1-θ)*T))) := by
  intro N len
  have hN₂ := tendsto_crossoverCompactCubicTruncationRange_sq_div L hL
  have hN := tendsto_crossoverCompactCubicTruncationRange_div L hL
  have hOmit : Tendsto (fun n ↦ ((L n-m n:ℕ):ℝ)*t n) atTop (𝓝 ((1-θ)*T)) := by
    refine ((hθ.const_sub 1).mul hT).congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hne : (L n:ℝ)≠0 := (Nat.cast_pos.mpr (show 0<L n from hn)).ne'
    rw [Nat.cast_sub (hm n),← mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hne]
  have hN₁t : Tendsto (fun n ↦ (N n:ℝ)*t n) atTop (𝓝 0) := by
    have h := hN.mul hT
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hne : (L n:ℝ)≠0 := (Nat.cast_pos.mpr (show 0<L n from hn)).ne'
    rw [← mul_assoc,div_mul_cancel₀ _ hne]
  have hN₂t : Tendsto (fun n ↦ (N n:ℝ)^2*t n) atTop (𝓝 0) := by
    have h := hN₂.mul hT
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hne : (L n:ℝ)≠0 := (Nat.cast_pos.mpr (show 0<L n from hn)).ne'
    rw [← mul_assoc,div_mul_cancel₀ _ hne]
  have hInside : Tendsto (fun n ↦ (((len n:ℝ)+(N n:ℝ)^2)*t n)) atTop (𝓝 ((1-θ)*T)) := by
    have h := (hOmit.add (hN₁t.const_mul 2)).add hN₂t
    simp only [mul_zero,add_zero] at h
    refine h.congr fun n ↦ ?_
    dsimp only [len]
    push_cast
    ring
  have hTail := tendsto_crossoverCompactCubicTruncationRange_geometric L hL hr₀ hr
  simpa only [zero_add] using hTail.add hInside.sqrt

set_option maxHeartbeats 15000000 in
theorem eventually_crossoverCompactCubicPrefix_geometry
    (L m : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hm : ∀ n,m n≤L n)
    {θ : ℝ} (hθ₀ : 1/3<θ) (hθ₁ : θ<1)
    (hθ : Tendsto (fun n ↦ (m n:ℝ)/(L n:ℝ)) atTop (𝓝 θ)) :
    let N n := crossoverCompactCubicTruncationRange (L n)
    let len n := L n-m n+2*N n
    ∀ᶠ n in atTop,0<m n ∧ m n<L n ∧ 2*N n≤m n ∧ 3*len n≤2*L n := by
  intro N len
  have hN : Tendsto (fun n ↦ (N n:ℝ)/(L n:ℝ)) atTop (𝓝 0) :=
    tendsto_crossoverCompactCubicTruncationRange_div L hL
  have hN₂ : Tendsto (fun n ↦ 2*(N n:ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using hN.const_mul 2
  have hLen : Tendsto (fun n ↦ (len n:ℝ)/(L n:ℝ)) atTop (𝓝 (1-θ)) := by
    have h := (hθ.const_sub 1).add hN₂
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hne : (L n:ℝ)≠0 := (Nat.cast_pos.mpr (show 0<L n from hn)).ne'
    dsimp only [len]
    rw [Nat.cast_add,Nat.cast_sub (hm n),Nat.cast_mul,Nat.cast_ofNat,add_div,sub_div,div_self hne]
  have hθpos : 0<θ := by linarith only [hθ₀]
  have hSmall : 1-θ<2/3 := by linarith only [hθ₀]
  filter_upwards [hL.eventually_ge_atTop 1,hθ.eventually (Ioi_mem_nhds (half_lt_self hθpos)),
    hθ.eventually_lt_const hθ₁,hN₂.eventually_lt_const (half_pos hθpos),
    hLen.eventually_lt_const hSmall] with n hLn hm₀ hm₁ hNn hln
  have hLpos : 0<(L n:ℝ) := Nat.cast_pos.mpr (show 0<L n from hLn)
  have hmPos : 0<(m n:ℝ) := (mul_pos (half_pos hθpos) hLpos).trans ((lt_div_iff₀ hLpos).mp hm₀)
  have hmLt : (m n:ℝ)<L n := by simpa only [one_mul] using (div_lt_iff₀ hLpos).mp hm₁
  have hInside : 2*(N n:ℝ)<m n := (div_lt_div_iff_of_pos_right hLpos).mp (hNn.trans hm₀)
  have hShort : 3*(len n:ℝ)≤2*(L n:ℝ) := by linarith only [(div_lt_iff₀ hLpos).mp hln]
  exact ⟨Nat.cast_pos.mp hmPos,by exact_mod_cast hmLt,by exact_mod_cast hInside.le,by exact_mod_cast hShort⟩

end NHBandPoisson
