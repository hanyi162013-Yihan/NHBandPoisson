module

public import NHBandPoisson.SingleCutScale

/-! The unfolding factor grows and makes bounded shifts negligible even
on the width-dependent density variation scale. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 900000 in
theorem singleCut_unfoldingScale {c : ℝ} (hc : 0<c) (W L : ℕ → ℕ) (ν : ℕ → ℝ)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n) (hν : ∀ n, c≤ν n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : SingleCutBandwidthScale W L) :
    let N (n : ℕ) := W n*L n
    let s (n : ℕ) := Real.sqrt ((N n:ℝ)*ν n)
    (∀ n, 0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun n ↦ (W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))/s n) atTop (𝓝 0) := by
  intro N s
  have hNr : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hN₀ (n : ℕ) : 0<(N n:ℝ) := by
    have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
    unfold N
    exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) hL₀
  have hS (n : ℕ) : 0<s n :=
    Real.sqrt_pos_of_pos (mul_pos (hN₀ n) (hc.trans_le (hν n)))
  have hLower (n : ℕ) : Real.sqrt c*Real.sqrt (N n:ℝ) ≤ s n := by
    rw [← Real.sqrt_mul hc.le, mul_comm c]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le)
  have hS_top : Tendsto s atTop atTop := by
    have hs := (Real.tendsto_sqrt_atTop.comp hNr).const_mul_atTop (Real.sqrt_pos_of_pos hc)
    exact tendsto_atTop_mono hLower hs
  let q (n : ℕ) := (W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))/s n
  have hq (n : ℕ) : 0≤q n := by unfold q; positivity
  have hBound : Tendsto (fun n ↦ ((W n:ℝ)^2*Real.log (N n:ℝ)/(N n:ℝ))/c) atTop (𝓝 0) := by
    have hS' : Tendsto (fun n ↦ (W n:ℝ)^2*Real.log (N n:ℝ)/(N n:ℝ)) atTop (𝓝 0) := h
    simpa only [zero_div] using hS'.div_const c
  have hq₂ : Tendsto (fun n ↦ (q n)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hBound
    apply Eventually.of_forall
    intro n
    have hW₁ : (1:ℝ)≤W n := by exact_mod_cast hW n
    have hLog₀ : 0≤Real.log (2*(W n:ℝ)) := Real.log_nonneg (by linarith)
    have hNW : 2*(W n:ℝ)≤(N n:ℝ) := by
      dsimp only [N]
      exact_mod_cast (show 2*W n≤W n*L n by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ ((by decide : 2≤4).trans (hL n)))
    have hLog := Real.log_le_log (by positivity : 0<2*(W n:ℝ)) hNW
    have hS₂ : (s n)^2=(N n:ℝ)*ν n :=
      Real.sq_sqrt (mul_nonneg (hN₀ n).le (hc.le.trans (hν n)))
    unfold q
    rw [div_pow,mul_pow,Real.sq_sqrt hLog₀,hS₂]
    calc
      _≤(W n:ℝ)^2*Real.log (2*(W n:ℝ))/((N n:ℝ)*c) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (hN₀ n) hc)
          (mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le)
      _≤(W n:ℝ)^2*Real.log (N n:ℝ)/((N n:ℝ)*c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (sq_nonneg _)) (by positivity)
      _=_ := by rw [div_div]
  refine ⟨hS,hS_top,?_⟩
  have hRoot := (Real.continuous_sqrt.tendsto 0).comp hq₂
  rw [Real.sqrt_zero] at hRoot
  refine hRoot.congr' (Eventually.of_forall fun n ↦ ?_)
  change Real.sqrt ((q n)^2)=q n
  exact Real.sqrt_sq (hq n)

theorem poisson_unfoldingScale {c : ℝ} (hc : 0<c) (W L : ℕ → ℕ) (ν : ℕ → ℝ)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n) (hν : ∀ n, c≤ν n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    let N (n : ℕ) := W n*L n
    let s (n : ℕ) := Real.sqrt ((N n:ℝ)*ν n)
    (∀ n, 0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun n ↦ (W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))/s n) atTop (𝓝 0) :=
  singleCut_unfoldingScale hc W L ν hW hL hν hN (singleCutBandwidthScale_of_poisson hN h)

end NHBandPoisson
