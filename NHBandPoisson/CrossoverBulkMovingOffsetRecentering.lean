module

public import NHBandPoisson.CrossoverBulkSpectralRecentering
public import NHBandPoisson.CrossoverMicroscopicGeometry
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Moving microscopic configurations reduce to traceless moving
configurations by absorbing their mean into the bulk pin. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology BigOperators

namespace NHBandPoisson

theorem continuous_crossoverMicroscopicOffsetMean (k : ℕ) :
    Continuous (crossoverMicroscopicOffsetMean (k:=k)) := by
  unfold crossoverMicroscopicOffsetMean
  exact (continuous_finsetSum _ (fun i _ ↦ continuous_apply i)).div_const _

theorem crossoverMicroscopicTestPoint_eq_recentered {k : ℕ}
    (L W : ℝ) (a : ℂ) (d : Fin k→ℂ) (i : Fin k) :
    crossoverMicroscopicTestPoint L W a (d i) =
      crossoverMicroscopicTestPoint L W
        (crossoverMicroscopicTestPoint L W a (crossoverMicroscopicOffsetMean d))
        (d i-crossoverMicroscopicOffsetMean d) := by
  unfold crossoverMicroscopicTestPoint
  ring

theorem tendsto_crossoverBulkMovingOffset_recenter
    (k : ℕ) {δ : ℝ} (hδ : 0<δ)
    (L W : ℕ→ℝ) (hL : ∀ n,1≤L n) (hW : Tendsto W atTop atTop)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hB : δ≤1-‖a₀‖^2)
    (d : ℕ→Fin (k+1)→ℂ) (d₀ : Fin (k+1)→ℂ) (hd : Tendsto d atTop (𝓝 d₀)) :
    let mean n := crossoverMicroscopicOffsetMean (d n)
    let b n := crossoverMicroscopicTestPoint (L n) (W n) (a n) (mean n)
    let x n (i : Fin (k+1)) := d n i-mean n
    let x₀ (i : Fin (k+1)) := d₀ i-crossoverMicroscopicOffsetMean d₀
    Tendsto b atTop (𝓝 a₀) ∧ (∀ᶠ n in atTop,δ/2≤1-‖b n‖^2) ∧
    Tendsto x atTop (𝓝 x₀) ∧ (∀ n,(Matrix.diagonal (x n)).trace=0) ∧
      (Matrix.diagonal x₀).trace=0 ∧
    ∀ n i,crossoverMicroscopicTestPoint (L n) (W n) (a n) (d n i) =
      crossoverMicroscopicTestPoint (L n) (W n) (b n) (x n i) := by
  intro mean b x x₀
  have hm : Tendsto mean atTop (𝓝 (crossoverMicroscopicOffsetMean d₀)) :=
    (continuous_crossoverMicroscopicOffsetMean _).continuousAt.tendsto.comp hd
  let R := ‖crossoverMicroscopicOffsetMean d₀‖+1
  have hR : 0<R := by unfold R; positivity
  have hBound : ∀ᶠ n in atTop,‖mean n‖≤R := hm.norm.eventually_le_const (lt_add_one _)
  let u n := if ‖mean n‖≤R then mean n else 0
  have hu (n : ℕ) : ‖u n‖≤R := by unfold u; split_ifs with h <;> simp [h,hR.le]
  have hb₀ := tendsto_crossoverMicroscopicTestPoint L W hL hW a u a₀ ha hR.le hu
  have hb : Tendsto b atTop (𝓝 a₀) := hb₀.congr' (hBound.mono fun n hn ↦ by simp only [u,ite_eq_left hn,b])
  refine ⟨hb,?_,?_,?_,?_,?_⟩
  · have h := hb.norm.pow 2
    have hBound : ‖a₀‖^2<1-δ/2 := by linarith only [hB,hδ]
    filter_upwards [h.eventually_le_const hBound] with n hn
    linarith only [hn]
  · apply tendsto_pi_nhds.mpr
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hd).sub hm
  · intro n
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,x,mean] using
      sum_sub_crossoverMicroscopicOffsetMean (Nat.succ_pos k) (d n)
  · simpa only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,x₀] using
      sum_sub_crossoverMicroscopicOffsetMean (Nat.succ_pos k) d₀
  · intro n i
    exact crossoverMicroscopicTestPoint_eq_recentered (L n) (W n) (a n) (d n) i

end NHBandPoisson
