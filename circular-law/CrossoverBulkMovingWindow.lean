module

public import CrossoverBulkWindowLimit
public import NHBandPoisson.CrossoverBulkLocallyUniformLimit

/-! Microscopic divided densities at moving bulk centers converge locally
uniformly, and bounded windows converge in total variation. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_crossoverCenterCanonicalLimit_pos_trace_zero (j : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ x : Fin (j+1)→ℂ,(diagonal x).trace=0 ∧ 0<(crossoverCenterCanonicalLimit j hσ x).re := by
  let ν := crossoverCenterPointProcessLaw hσ
  have hν : IsCrossoverCenterPointProcess σ ν := isCrossoverCenterPointProcessLaw hσ
  have h := (hν.tendsto_largeDiskCounts hσ).2.2.2.1 (j+1)
  obtain ⟨R,hR,hMom⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually_const_lt zero_lt_one)).exists
  have hD : 0<(R^2)^(j+1) := by positivity
  have hI : 0<∫ x in closedBall (0:Fin (j+1)→ℂ) R,crossoverCenterCanonicalFactorialDensity j hσ x := by
    rw [← hν.integral_diskCount_descFactorial hσ hR.le j]
    simpa only [zero_mul] using (lt_div_iff₀ hD).mp hMom
  obtain ⟨x,hx⟩ : ∃ x,0<crossoverCenterCanonicalFactorialDensity j hσ x := by
    by_contra! hNo
    exact (not_lt_of_ge (integral_nonpos hNo)) hI
  have hX : 0<(crossoverCenterCanonicalLimit j hσ x).re := by
    unfold crossoverCenterCanonicalFactorialDensity crossoverCenterFactorialDensity at hx
    have hd : 0 < Real.pi^(j+1)*∏ i : Fin (j+1),(i.val.factorial:ℝ) := by
      apply mul_pos (by positivity)
      exact Finset.prod_pos fun i _ ↦ by exact_mod_cast Nat.factorial_pos i.val
    have hn := (lt_div_iff₀ hd).mp hx
    rw [zero_mul] at hn
    exact pos_of_mul_pos_right hn (sq_nonneg _)
  let y (i : Fin (j+1)) := x i-crossoverMicroscopicOffsetMean x
  refine ⟨y,?_,?_⟩
  · simpa only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,y] using
      sum_sub_crossoverMicroscopicOffsetMean (Nat.succ_pos j) x
  · have ht := crossoverCenterCanonicalLimit_translate j hσ x (-crossoverMicroscopicOffsetMean x)
    change 0<(crossoverCenterCanonicalLimit j hσ y).re
    simpa only [y,sub_eq_add_neg,ht] using hX

set_option maxHeartbeats 7000000 in
theorem exists_crossoverBulkFiniteDivided_locallyUniform_shape
    {τ : ℝ} (hτ : 0<τ) (l r : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+r n:ℕ):ℝ))) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀))
    (hσ : 0<τ/(1-‖a₀‖^2)) (j : ℕ) :
    ∃ θ≥(0:ℝ),TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (r n) (j+1) (a n))
      (fun x ↦ θ*(crossoverCenterCanonicalLimit j hσ x).re) atTop := by
  let δ := (1-‖a₀‖^2)/2
  have hSq : ‖a₀‖^2<1 := by nlinarith [norm_nonneg a₀, mul_pos (sub_pos.mpr ha₀) (show 0<1+‖a₀‖ by positivity)]
  have hδ : 0<δ := div_pos (sub_pos.mpr hSq) two_pos
  have hδ₁ : δ≤1 := by unfold δ; linarith only [sq_nonneg ‖a₀‖]
  have hA₀ : δ≤1-‖a₀‖^2 := by unfold δ at *; linarith only [hδ]
  have hAStrict : ‖a₀‖^2<1-δ := by unfold δ at *; linarith only [hδ]
  let b n := if δ≤1-‖a n‖^2 then a n else a₀
  have hb : b=ᶠ[atTop] a := ((ha.norm.pow 2).eventually_le_const hAStrict).mono fun n hn ↦ by
    exact ite_eq_left (by linarith only [hn])
  have hBBulk n : δ≤1-‖b n‖^2 := by unfold b; split_ifs with h; exact h; exact hA₀
  let R n := max (j+1) (r n)
  let L n := max 1 (l n-1)
  have hR : R=ᶠ[atTop] r := (hr.eventually_ge_atTop (j+1)).mono fun n hn ↦ max_eq_right hn
  have hL : (fun n ↦ 1+L n)=ᶠ[atTop] l := (hl.eventually_ge_atTop 2).mono fun n hn ↦ by
    change 1+max 1 (l n-1)=l n
    omega
  have hL' : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n ↦ le_max_right _ _) ((tendsto_sub_atTop_nat 1).comp hl)
  have hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((R n+1:ℕ):ℝ)) atTop (𝓝 τ) := by
    refine hA.congr' ?_
    filter_upwards [hR,hL] with n hr' hl'
    rw [hr',← hl']
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  obtain ⟨x,hx,hxPos⟩ := exists_crossoverCenterCanonicalLimit_pos_trace_zero j hσ
  obtain ⟨θ,hθ,hU⟩ := exists_tendstoLocallyUniformly_crossoverBulkFiniteDivided_of_positive_sample
    hδ hδ₁ hτ b a₀ (ha.congr' hb.symm) hA₀ hBBulk R L (hr.congr' hR.symm) hL'
    (fun _ ↦ zero_lt_one.trans_le (le_max_left _ _))
    (fun _ ↦ Nat.lt_succ_of_le (le_max_left _ _)) hRatio hσ x hx hxPos
  refine ⟨θ,hθ,hU.congr_inseparable ?_⟩
  filter_upwards [hb,hR,hL] with n hn hr' hl'
  intro x
  apply Inseparable.of_eq
  change 1+L n=l n at hl'
  rw [hn,hr',hl']

set_option maxHeartbeats 5600000 in
theorem crossover_bulk_divided_and_window
    {τ : ℝ} (hτ : 0<τ)
    (l r : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+r n:ℕ):ℝ))) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀))
    (hσ : 0<τ/(1-‖a₀‖^2)) :
    (∀ j,TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (r n) (j+1) (a n))
      (fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re) atTop) ∧
    (∀ {B : Set ℂ},MeasurableSet B → Bornology.IsBounded B → Tendsto (fun n ↦ tvDist
      ((crossoverBulkSpectralLaw (l n) (r n) (a n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((crossoverCenterPointProcessLaw hσ:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0)) := by
  choose θ hθ hShape using exists_crossoverBulkFiniteDivided_locallyUniform_shape hτ l r hl hr hA a a₀ ha₀ ha hσ
  let v : ℕ→ℝ
    | 0 => 1
    | j+1 => θ j
  exact crossover_bulk_divided_and_window_of_dividedShape hτ l r hl hr hLen hA a a₀ ha₀ ha hσ
    v rfl hθ hShape

/-- The critical matrix limit throughout the bulk, with factorial and
divided densities in microscopic units and the window law in total variation. -/
theorem critical_crossover_throughout_bulk
    {τ : ℝ} (hτ : 0<τ)
    (l r : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+r n:ℕ):ℝ))) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀)) :
    let hσ : 0<τ/(1-‖a₀‖^2) := div_pos hτ
      (sub_pos.mpr (by nlinarith [norm_nonneg a₀, mul_pos (sub_pos.mpr ha₀) (show 0<1+‖a₀‖ by positivity)]))
    (∀ j,TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteFactorialDensity (l n) (r n) (j+1) (a n))
      (crossoverCenterCanonicalFactorialDensity j hσ) atTop) ∧
    (∀ j,TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (r n) (j+1) (a n))
      (fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re) atTop) ∧
    (∀ {B : Set ℂ},MeasurableSet B → Bornology.IsBounded B → Tendsto (fun n ↦ tvDist
      ((crossoverBulkSpectralLaw (l n) (r n) (a n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((crossoverCenterPointProcessLaw hσ:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0)) := by
  intro hσ
  let L n := max 2 (l n)
  have hL : L=ᶠ[atTop] l := (hl.eventually_ge_atTop 2).mono fun n hn ↦ max_eq_right hn
  have hSize n : 3≤L n+1 := Nat.succ_le_succ (le_max_left _ _)
  have hA' : Tendsto (fun n ↦ (L n+1:ℝ)/(((1+r n:ℕ):ℝ))) atTop (𝓝 τ) :=
    hA.congr' (hL.mono fun n hn ↦ by dsimp only; rw [hn])
  obtain ⟨hDiv,hWindow⟩ := crossover_bulk_divided_and_window hτ L r (hl.congr' hL.symm) hr hSize
    hA' a a₀ ha₀ ha hσ
  have hD j : TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (r n) (j+1) (a n))
      (fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re) atTop :=
    (hDiv j).congr_inseparable (hL.mono fun n hn x ↦ Inseparable.of_eq (by rw [hn]))
  refine ⟨fun j ↦ ?_,hD,fun hB hBound ↦ (hWindow hB hBound).congr' (hL.mono fun n hn ↦ by rw [hn])⟩
  simpa only [one_mul] using tendstoLocallyUniformly_crossoverBulkFiniteFactorialDensity_of_divided
    hσ l r a j 1 (by simpa only [one_mul] using hD j)

end NHBandPoisson
