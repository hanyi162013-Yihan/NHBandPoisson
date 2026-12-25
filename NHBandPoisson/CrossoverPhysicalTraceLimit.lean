module

public import NHBandPoisson.CrossoverPhysicalTraceEstimate

/-! Uniform microscopic bounds and vanishing fixed-lag traces imply
vanishing ordinary trace in the frozen physical residual. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Kronecker Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "I[" l "]" => Fin (l+1)×(F×F)
local notation "D[" l "]" => Matrix (I[l]) (I[l]) ℂ

theorem tendsto_trace_crossoverPhysicalFlatResidual_of_lag_bounds
    (l : ℕ→ℕ) (a : ℕ→ℂ) {δ B : ℝ} (hδ : 0<δ) (hB : 0≤B)
    (hL : ∀ n,3≤l n+1) (ha : ∀ n,δ≤1-‖a n‖^2)
    (u : ∀ n,Fin (l n+1)→ComplexUnitary F) (X : ∀ n,D[l n]) :
    let e n := ginibreRingAugmentedTensorEquiv (l n) (k+1)
    let E n := (crossoverPhysicalGaugedResidual (u n) (X n)).submatrix (e n) (e n)
    let b₁₂ n (i j : Fin (l n+1)) := ‖(ginibreSiteEdgeBlock (E n) (.inl i) (.inr j)).trace‖
    let b₂₁ n (i j : Fin (l n+1)) := ‖(ginibreSiteEdgeBlock (E n) (.inr i) (.inl j)).trace‖
    (∀ n i j,b₁₂ n i j≤B/(l n+1:ℝ) ∧ b₂₁ n i j≤B/(l n+1:ℝ)) →
    (∀ m,∀ η>0,∀ᶠ n in atTop,∀ i j,cyclicBlockDistance i j≤m →
      b₁₂ n i j≤η/(l n+1:ℝ) ∧ b₂₁ n i j≤η/(l n+1:ℝ)) →
    let G n := crossoverRingUngaugeAugmented (u n) (ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n))
    Tendsto (fun n ↦ ((G n)⁻¹*ginibreResidualOffDiagonal (X n)).trace) atTop (𝓝 0) := by
  intro e E b₁₂ b₂₁ hAll hNear G
  obtain ⟨C,r,hC,hr,hr₁,H⟩ :=
    exists_norm_trace_crossoverPhysicalFlatResidual_le_of_cut_blocks hδ
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hGeom : Tendsto (fun m : ℕ ↦ C*(B*r^m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul B).const_mul C)
  obtain ⟨m,hm⟩ := Filter.Eventually.exists (hGeom.eventually (gt_mem_nhds (half_pos hε)))
  let η := ε/(2*C)
  have hη : 0<η := div_pos hε (mul_pos two_pos hC)
  have hScale : C*η=ε/2 := by unfold η; field_simp [hC.ne']
  apply Filter.eventually_atTop.mp
  filter_upwards [hNear m η hη] with n hn
  have hn₀ : 0<(l n+1:ℝ) := by positivity
  have hb₀ : 0≤B/(l n+1:ℝ) := div_nonneg hB hn₀.le
  have hη₀ : 0≤η/(l n+1:ℝ) := div_nonneg hη.le hn₀.le
  have h := H (hL n) (a n) (ha n) (u n) (X n) m hb₀ hη₀ (hAll n) hn
  change ‖((G n)⁻¹*ginibreResidualOffDiagonal (X n)).trace‖≤
    C*((l n+1:ℝ)*(η/(l n+1:ℝ))+((l n+1:ℝ)*(B/(l n+1:ℝ)))*r^m) at h
  have hCancel (t : ℝ) : (l n+1:ℝ)*(t/(l n+1:ℝ))=t := by field_simp
  rw [hCancel η,hCancel B,mul_add,hScale] at h
  rw [dist_zero_right]
  exact h.trans_lt (by linarith only [hm])

end NHBandPoisson
