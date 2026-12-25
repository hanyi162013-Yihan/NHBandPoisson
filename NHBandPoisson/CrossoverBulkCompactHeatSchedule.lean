module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! The moving bulk heat clock has the effective time required by the
compact likelihood when the ring length and width grow together. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def crossoverBulkCompactHeatStep (W q : ℝ) : ℝ :=
  (3:ℝ)/(2*W*(1-q))

theorem crossoverBulkCompactHeatStep_pos {W q : ℝ} (hW : 0<W) (hq : q<1) :
    0<crossoverBulkCompactHeatStep W q :=
  div_pos (by norm_num) (mul_pos (by positivity) (sub_pos.mpr hq))

theorem crossoverBulkCompactHeatStep_scale {W q : ℝ} (hW : 0<W) (hq : q<1) :
    W*(1-q)/3=(2*crossoverBulkCompactHeatStep W q)⁻¹ := by
  unfold crossoverBulkCompactHeatStep
  have hq' := (sub_pos.mpr hq).ne'
  field_simp

theorem tendsto_crossoverBulkCompactHeatSchedule
    (L : ℕ→ℕ) (W q : ℕ→ℝ) (hW : ∀ n,0<W n) (hWlim : Tendsto W atTop atTop)
    {q₀ τ : ℝ} (hq₀ : q₀<1) (hq : Tendsto q atTop (𝓝 q₀))
    (hq₁ : ∀ n,q n<1) (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ)) :
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let S := (3:ℝ)/(2*(1-q₀))
    (∀ n,0<t n) ∧ (∀ n,W n*(1-q n)/3=(2*t n)⁻¹) ∧
      Tendsto t atTop (𝓝 0) ∧ Tendsto (fun n ↦ W n*t n) atTop (𝓝 S) ∧
      Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 (τ*S)) := by
  intro t S
  let u n := (3:ℝ)/(2*(1-q n))
  have hU : Tendsto u atTop (𝓝 S) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub hq))
      (mul_ne_zero (by norm_num) (sub_pos.mpr hq₀).ne')
  have hT (n : ℕ) : t n=(W n)⁻¹*u n := by
    have hq' := (sub_pos.mpr (hq₁ n)).ne'
    dsimp only [t,u,crossoverBulkCompactHeatStep]
    field_simp
  have hSmall : Tendsto t atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (W n)⁻¹*u n) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,zero_mul] using (tendsto_inv_atTop_zero.comp hWlim).mul hU
    exact h.congr fun n ↦ (hT n).symm
  refine ⟨fun n ↦ crossoverBulkCompactHeatStep_pos (hW n) (hq₁ n),
    fun n ↦ crossoverBulkCompactHeatStep_scale (hW n) (hq₁ n),hSmall,?_,?_⟩
  · refine hU.congr fun n ↦ ?_
    rw [hT,← mul_assoc,mul_inv_cancel₀ (hW n).ne',one_mul]
  · simpa only [hT,← mul_assoc,div_eq_mul_inv] using hRatio.mul hU

end NHBandPoisson
