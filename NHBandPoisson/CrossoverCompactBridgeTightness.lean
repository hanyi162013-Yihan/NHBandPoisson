module

public import NHBandPoisson.CrossoverCompactBridgeContinuousModulus
public import NHBandPoisson.CrossoverCompactBridgePathRange
public import NHBandPoisson.UnitPathModulusTightness

/-! The compact spectral heat bridge laws are tight in the uniform
topology as the step length goes to zero at positive total time. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

private theorem crossoverDyadicCompactOscillationScale (l : ℕ) (hl : 1≤l)
    {τ Δ T : ℝ} (hτ : 0<τ) (hΔ : 0<Δ) (hΔ₁ : Δ≤1/2)
    (hT : (l+1:ℝ)*τ≤T) (hStep : τ≤Δ) :
    ∃ d r : ℕ,l+1≤2^d ∧ r≤d ∧ (l+1:ℝ)*Δ+1≤(2:ℝ)^r ∧
      (2:ℝ)^d*τ≤2*T ∧ (2:ℝ)^r*τ≤(2*T+4)*Δ := by
  let L := l+1
  let x := (L:ℝ)*Δ+1
  let N := ⌈x⌉₊
  let d := Nat.clog 2 L
  let r := Nat.clog 2 N
  have hTL : (L:ℝ)*τ≤T := by simpa only [L,Nat.cast_add,Nat.cast_one] using hT
  have hL : (2:ℝ)≤L := by exact_mod_cast (show 2≤l+1 by omega)
  have hL' : 0<L := Nat.succ_pos l
  have hx : 0<x := by unfold x; positivity
  have hN : 0<N := by
    by_contra! h
    have h0 : N=0 := Nat.eq_zero_of_le_zero h
    have h' : x≤(N:ℝ) := Nat.le_ceil x
    rw [h0,Nat.cast_zero] at h'
    exact (not_le_of_gt hx) h'
  have hNL : N≤L := by
    apply Nat.ceil_le.mpr
    unfold x
    have h := mul_le_mul_of_nonneg_left hΔ₁ (show 0≤(L:ℝ) from Nat.cast_nonneg _)
    linarith only [h,hL]
  have hPad : L≤2^d := Nat.le_pow_clog (by decide) _
  have hR : r≤d := Nat.clog_mono_right 2 hNL
  have hNpad : (N:ℝ)≤(2:ℝ)^r := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1<(2:ℕ)) N)
  have hD : (2:ℝ)^d≤2*(L:ℝ) := by exact_mod_cast pow_two_clog_le_double hL'
  have hRt : (2:ℝ)^r≤2*(N:ℝ) := by exact_mod_cast pow_two_clog_le_double hN
  have hTN : (2:ℝ)^r*τ≤(2*T+4)*Δ := calc
    _ ≤ (2*(N:ℝ))*τ := mul_le_mul_of_nonneg_right hRt hτ.le
    _ ≤ (2*(x+1))*τ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hx.le).le (by positivity)) hτ.le
    _ = 2*((L:ℝ)*τ)*Δ+4*τ := by unfold x; ring
    _ ≤ 2*T*Δ+4*Δ := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTL (by norm_num)) hΔ.le)
      (mul_le_mul_of_nonneg_left hStep (by norm_num))
    _ = _ := by ring
  have hX : (l+1:ℝ)*Δ+1≤(2:ℝ)^r := by
    simpa only [x,L,Nat.cast_add,Nat.cast_one] using (Nat.le_ceil x).trans hNpad
  refine ⟨d,r,hPad,hR,hX,?_,hTN⟩
  exact (mul_le_mul_of_nonneg_right hD hτ.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTL (by norm_num))

private theorem crossoverCompactOscillationFactor (C ε τ : ℝ) {d r : ℕ} (hr : r≤d) :
    (((C*((2:ℝ)^(d-r))^(1/4:ℝ))/(ε/3))^(2*(2:ℕ))*((2:ℝ)^r*τ)^2) =
      (C/(ε/3))^4*((2:ℝ)^d*τ)*((2:ℝ)^r*τ) := by
  have hQuarter : (((2:ℝ)^(d-r))^(1/4:ℝ))^4=(2:ℝ)^(d-r) := by
    calc
      _ = ((2:ℝ)^(d-r))^((1/4:ℝ)*(4:ℕ)) :=
        calc
          _ = ((((2:ℝ)^(d-r))^(1/4:ℝ)))^((4:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
          _ = _ := (Real.rpow_mul (by positivity) (1/4:ℝ) 4).symm
      _ = _ := by rw [show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one]
  have hPow : (2:ℝ)^(d-r)*(2:ℝ)^r=(2:ℝ)^d := by rw [← pow_add,Nat.sub_add_cancel hr]
  change ((C*((2:ℝ)^(d-r))^(1/4:ℝ))/(ε/3))^4*((2:ℝ)^r*τ)^2=_
  rw [show C*((2:ℝ)^(d-r))^(1/4:ℝ)/(ε/3)=(C/(ε/3))*((2:ℝ)^(d-r))^(1/4:ℝ) by ring,
    mul_pow,hQuarter,← hPow]
  ring

set_option maxHeartbeats 7600000 in
theorem isTightMeasureSet_crossoverCompactBridgeInterpolatedLaw (k : ℕ) (hk : 0<k)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax)
    (l : ℕ→ℕ) (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    (hStep : Tendsto τ atTop (𝓝 0))
    (hTime : ∀ᶠ n in atTop,TMin≤(l n+1:ℝ)*τ n ∧ (l n+1:ℝ)*τ n≤TMax) :
    IsTightMeasureSet (range fun n ↦
      (crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n):Measure C(unitInterval,E[k]))) := by
  let P (n : ℕ) : Measure C(unitInterval,E[k]) := crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n)
  let _ : ∀ n,IsFiniteMeasure (P n) := fun n ↦ inferInstanceAs
    (IsFiniteMeasure (crossoverCompactBridgeInterpolatedLaw k (l n) (hτ n):Measure C(unitInterval,E[k])))
  let K := closedBall (0:E[k]) (Real.sqrt k)
  have hK : IsCompact K := isCompact_closedBall _ _
  apply isTightMeasureSet_range_of_eventual_path_oscillation P hK
    (fun n ↦ ae_crossoverCompactBridgeInterpolatedLaw_mem_closedBall (hτ n))
  intro ε hε η hη
  by_cases hηTop : η=⊤
  · exact ⟨1,zero_lt_one,Eventually.of_forall fun _ ↦ hηTop ▸ le_top⟩
  obtain ⟨C,hC,H⟩ := exists_crossoverCompactBridge_interpolatedOscillation_le k hk hMin hMax 2 le_rfl
  let A := 2*TMax+4
  let B := (C/(ε/3))^4*(2*TMax)*A
  have hT : 0<TMax := hMin.trans_le hMax
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  have hη' : 0<η.toReal := ENNReal.toReal_pos hη.ne' hηTop
  let Δ := min (1/2:ℝ) (min (TMin/(2*A)) (η.toReal/B))
  have hΔ : 0<Δ := lt_min (by norm_num) (lt_min (div_pos hMin (by positivity)) (div_pos hη' hB))
  have hΔ₁ : Δ≤1/2 := min_le_left _ _
  have hSmall : A*Δ≤TMin/2 := by
    have hΔA : Δ≤TMin/(2*A) := (min_le_right _ _).trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_left hΔA hA.le
    exact h.trans_eq (by field_simp)
  have hErr : B*Δ≤η.toReal := by
    have hΔB : Δ≤η.toReal/B := (min_le_right _ _).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_left hΔB hB.le
    exact h.trans_eq (by field_simp)
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [hTime,hStep.eventually (gt_mem_nhds hΔ),hStep.eventually (gt_mem_nhds hMin)] with n hn hτΔ hτMin
  have hl : 1≤l n := by
    by_contra hn'
    have hz : l n=0 := by omega
    rw [hz,Nat.cast_zero,zero_add,one_mul] at hn
    exact (not_le_of_gt hτMin) hn.1
  obtain ⟨d,r,hD,hR,hWindow,hFull,hShort⟩ := crossoverDyadicCompactOscillationScale (l n) hl
    (hτ n) hΔ hΔ₁ hn.2 hτΔ.le
  let μ := ginibreSpectralHeatBridge k (τ n) (l n)
  let g := crossoverCompactBridgeInterpolatedPath (k:=k) (l n)
  let S := unitPathOscillation (E:=E[k]) Δ ε
  change (μ.map g) S≤η
  rw [Measure.map_apply (measurable_crossoverCompactBridgeInterpolatedPath (l n))
    (isOpen_unitPathOscillation Δ ε).measurableSet]
  have hSub : g ⁻¹' S⊆{x : Fin (l n+1)→G[k] | ∃ s t : unitInterval,
        |(t:ℝ)-(s:ℝ)|≤Δ ∧ ε≤dist (g x s) (g x t)} := by
    rintro x ⟨s,t,hst,hLarge⟩
    refine ⟨s,t,?_,hLarge.le⟩
    change |(s:ℝ)-(t:ℝ)|≤Δ at hst
    rwa [abs_sub_comm (t:ℝ) (s:ℝ)]
  refine (measure_mono hSub).trans ((H (hτ n) hn.1 hn.2 hD hR
    (hShort.trans hSmall) hε hWindow).trans ?_)
  rw [crossoverCompactOscillationFactor C ε (τ n) hR,← ENNReal.ofReal_toReal hηTop]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (C/(ε/3))^4*(2*TMax)*(A*Δ) := mul_le_mul
      (mul_le_mul_of_nonneg_left hFull (by positivity)) hShort (mul_nonneg (pow_nonneg (by norm_num) r) (hτ n).le)
      (mul_nonneg (pow_nonneg (div_nonneg hC.le (by positivity)) 4) (by positivity))
    _ = B*Δ := by unfold B; ring
    _ ≤ _ := hErr

end NHBandPoisson
