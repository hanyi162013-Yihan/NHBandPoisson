module

public import NHBandPoisson.GibbsWidthLimits

/-! The box length used in the independent-path approximation. The
rounding to a whole number of blocks preserves both scale conditions. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

noncomputable def poissonPathBlocks (N : ℕ) : ℕ :=
  ⌈Real.sqrt ((N:ℝ)/Real.log (N:ℝ))⌉₊

theorem poissonPathBlocks_scale_bounds (N W : ℕ) (hN : 4≤N) :
    let L := Real.log (N:ℝ)
    let k := (poissonPathBlocks N:ℝ)
    let a := (W:ℝ)*L^(3/2:ℝ)/Real.sqrt (N:ℝ)
    0<k ∧ (W:ℝ)*L/k≤a ∧ (W:ℝ)*k*L^2/(N:ℝ)≤2*a := by
  let L := Real.log (N:ℝ)
  let s := Real.sqrt ((N:ℝ)/L)
  let k := (poissonPathBlocks N:ℝ)
  let a := (W:ℝ)*L^(3/2:ℝ)/Real.sqrt (N:ℝ)
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN₀ : (0:ℝ)<N := by linarith
  have hL : 0<L := Real.log_pos hN₁
  have hLle : L≤(N:ℝ) := (Real.log_le_sub_one_of_pos hN₀).trans (by linarith)
  have hs : 1≤s := by
    unfold s
    rw [Real.le_sqrt (by norm_num) (div_nonneg hN₀.le hL.le),one_pow]
    exact (le_div_iff₀ hL).mpr (by linarith)
  have hs' : 0<s := zero_lt_one.trans_le hs
  have hsk : s≤k := Nat.le_ceil _
  have hk : 0<k := hs'.trans_le hsk
  have hk' : k≤2*s := (Nat.ceil_lt_add_one hs'.le).le.trans (by linarith)
  have hSq : Real.sqrt (N:ℝ)^2=(N:ℝ) := Real.sq_sqrt hN₀.le
  have hSqrtL : Real.sqrt L^2=L := Real.sq_sqrt hL.le
  have hSqrtN0 : Real.sqrt (N:ℝ)≠0 := (Real.sqrt_pos_of_pos hN₀).ne'
  have hSqrtL0 : Real.sqrt L≠0 := (Real.sqrt_pos_of_pos hL).ne'
  have he (t : ℝ) (ht : 0<t) : t^(3/2:ℝ)=t*Real.sqrt t := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add ht,Real.rpow_one,← Real.sqrt_eq_rpow]
  have he₁ : (W:ℝ)*L/s=a := by
    unfold s a
    rw [Real.sqrt_div hN₀.le,he L hL]
    field_simp
  have he₂ : (W:ℝ)*s*L^2/(N:ℝ)=a := by
    unfold s a
    rw [Real.sqrt_div hN₀.le,he L hL]
    field_simp
    rw [hSq,hSqrtL]
    ring
  refine ⟨hk,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hs' hsk).trans_eq he₁
  · calc
      _ ≤ (W:ℝ)*(2*s)*L^2/(N:ℝ) := by gcongr
      _ = 2*a := by rw [← he₂]; ring

theorem poissonPathBlocks_scale_tendsto (N W : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log (N n:ℝ)^(3/2:ℝ)/Real.sqrt (N n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (N n:ℝ)/(poissonPathBlocks (N n):ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (W n:ℝ)*(poissonPathBlocks (N n):ℝ)*Real.log (N n:ℝ)^2/(N n:ℝ)) atTop (𝓝 0) := by
  have h4 := hN.eventually (eventually_ge_atTop 4)
  constructor
  · apply squeeze_zero' ?_ ?_ h
    · filter_upwards [h4] with n hn
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤N n by omega))))
        (by positivity)
    · filter_upwards [h4] with n hn
      exact (poissonPathBlocks_scale_bounds (N n) (W n) hn).2.1
  · apply squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using h.const_mul (2:ℝ))
    · exact Eventually.of_forall fun n ↦ by positivity
    · filter_upwards [h4] with n hn
      exact (poissonPathBlocks_scale_bounds (N n) (W n) hn).2.2

end NHBandPoisson
