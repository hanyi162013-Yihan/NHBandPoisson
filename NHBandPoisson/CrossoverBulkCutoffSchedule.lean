module

public import NHBandPoisson.CrossoverBulkMicroscopicSourceBounds
public import NHBandPoisson.CrossoverMixedSourceEnergy

/-! The microscopic scales and source bounds for the signed contour
estimates are uniform on bounded offset sets. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 3100000 in
theorem eventually_crossoverBulkCutoffSchedule
    (k : ℕ) {δ τ V : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hV : 0≤V)
    (l W : ℕ→ℕ) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2) (ρMax : ℝ) (hρMax : 0<ρMax) :
    let H := τ+1
    let B₀ := Real.sqrt (2/τ)
    let Hρ := V*Real.sqrt H
    let ε n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let ρ n := V*ε n
    let e n := ‖a n‖+ρ n
    ∀ᶠ n : ℕ in atTop,
      (l n+1:ℝ)/W n≤H ∧ 0<ε n ∧ 0≤e n ∧ (e n)^2≤1-δ/2 ∧
      (W n:ℝ)*ε n≤B₀ ∧ (W n:ℝ)*(l n+1:ℝ)*(ε n)^2=1 ∧
      0≤ρ n ∧ ρ n≤ρMax ∧ (l n+1:ℝ)*ρ n≤Hρ ∧ 16*(V*ε n)^2≤δ/2 ∧
      ∀ d : Fin (k+1)→ℂ, ‖d‖≤V → ∀ i,‖a n+(ε n:ℂ)*d i‖≤e n := by
  intro H B₀ Hρ ε ρ e
  have hL (n : ℕ) : 0<(l n+1:ℝ) := by positivity
  have hW₀ (n : ℕ) : 0<(W n:ℝ) := Nat.cast_pos.mpr (hW n)
  have hε (n : ℕ) : 0<ε n := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (hL n) (hW₀ n)))
  have hMass : Tendsto (fun n ↦ (l n+1:ℝ)*(W n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_left (hW₀ n).le
      (by linarith only [Nat.cast_nonneg (α:=ℝ) (l n)])) hWide
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hMass)).const_mul V
    simpa only [ρ,ε,Function.comp_def,mul_zero] using this
  let gap := Real.sqrt (1-δ/2)-Real.sqrt (1-δ)
  have hGap : 0<gap := sub_pos.mpr (Real.sqrt_lt_sqrt (sub_nonneg.mpr hδ₁) (by linarith only [hδ]))
  have hSmall : 0<Real.sqrt (δ/32) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [hRatio.eventually_le_const (lt_add_one τ),hRatio.eventually_const_lt (half_lt_self hτ),
    hρ.eventually_le_const hρMax,hρ.eventually_le_const hGap,hρ.eventually_le_const hSmall]
    with n hAsp hAsp₀ hρMax₀ hρGap hρSmall
  have hρ₀ : 0≤ρ n := mul_nonneg hV (hε n).le
  have he₀ : 0≤e n := add_nonneg (norm_nonneg _) hρ₀
  have he : e n≤Real.sqrt (1-δ/2) := by
    have hS : ‖a n‖≤Real.sqrt (1-δ) := Real.le_sqrt_of_sq_le (by linarith only [ha n])
    unfold e
    unfold gap at hρGap
    linarith only [hS,hρGap]
  have hδ₂ : 0≤1-δ/2 := by linarith only [hδ₁]
  have hε₂ : (ε n)^2=((l n+1:ℝ)*(W n:ℝ))⁻¹ := by
    unfold ε
    rw [inv_pow,Real.sq_sqrt (mul_pos (hL n) (hW₀ n)).le]
  have hWε : (W n:ℝ)*ε n≤B₀ := by
    have hRatio' : (W n:ℝ)/(l n+1:ℝ)≤2/τ := by
      apply (div_le_div_iff₀ (hL n) hτ).mpr
      have h := (lt_div_iff₀ (hW₀ n)).mp hAsp₀
      linarith only [h]
    unfold ε B₀
    rw [mul_comm (l n+1:ℝ) (W n:ℝ),crossover_microscopic_scale (hW₀ n) (hL n)]
    exact Real.sqrt_le_sqrt hRatio'
  have hρL : (l n+1:ℝ)*ρ n≤Hρ := by
    have hEq : (l n+1:ℝ)*ε n=Real.sqrt ((l n+1:ℝ)/W n) := crossover_microscopic_scale (hL n) (hW₀ n)
    unfold ρ Hρ
    rw [mul_left_comm,hEq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAsp) hV
  have hScale : (W n:ℝ)*(l n+1:ℝ)*(ε n)^2=1 := by
    rw [mul_comm (W n:ℝ),hε₂,mul_inv_cancel₀ (mul_pos (hL n) (hW₀ n)).ne']
  have hVε : 16*(V*ε n)^2≤δ/2 := by
    have h := pow_le_pow_left₀ hρ₀ hρSmall 2
    rw [Real.sq_sqrt (by positivity)] at h
    change (V*ε n)^2≤δ/32 at h
    linarith only [h]
  refine ⟨hAsp,hε n,he₀,?_,hWε,hScale,hρ₀,hρMax₀,hρL,hVε,?_⟩
  · simpa only [Real.sq_sqrt hδ₂] using pow_le_pow_left₀ he₀ he 2
  · intro d hd i
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hε n).le]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm d i).trans hd) (hε n).le).trans_eq (mul_comm _ _)

end NHBandPoisson
