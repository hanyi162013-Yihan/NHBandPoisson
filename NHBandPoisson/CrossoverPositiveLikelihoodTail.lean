module

public import NHBandPoisson.CrossoverPositiveDefectRelativeMass
public import NHBandPoisson.CrossoverPositiveDefectHaarReadout
public import NHBandPoisson.CrossoverPositiveDefectUnion

/-! The exact positive likelihood outside a fixed chart has vanishing
mass in the additive tangent units throughout a bounded critical-ratio window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => GinibreHermitianComponent (k+1) → RingIncrements (n+1)
local notation "X[" k "," n "]" => Fin n → HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 6700000 in
theorem tendsto_lintegral_crossoverPositiveExactLikelihood_offBox
    (k : ℕ) (q : ℕ → ℝ) {δ H ε : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : 0 < H) (hε : 0 < ε)
    (hq : ∀ m, 0 ≤ q m) (hBulk : ∀ m, q m ≤ 1-δ)
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hWide : Tendsto (fun m ↦ (W m:ℝ)) atTop atTop)
    (hRatio : ∀ᶠ m in atTop, ((l m+1:ℕ):ℝ)/(W m:ℝ) ≤ H) :
    Tendsto (fun m ↦ ∫⁻ u in (ginibreFrameClippingBox (k := k) (n := l m) ε)ᶜ,
      ENNReal.ofReal (Real.exp (-(W m:ℝ)*ginibreFrameExactClosedRemainder (q m) u))
        ∂ginibreFrameQuadraticTangentMeasure k (l m) (q m) (W m)) atTop (𝓝 0) := by
  obtain ⟨r,A,B,P,b,hr,hA,hB,hP,hb,hChart,hBound⟩ :=
    exists_crossoverPositiveDefectSector_relative_bounds k hδ hδ₁ hH hε
  let w (m : ℕ) := (W m:ℝ)
  let d := Fintype.card (GinibreHermitianComponent (k+1))
  let s (m : ℕ) := P*Real.exp (-b*w m)
  let g (m : ℕ) := A*w m^d*Real.exp (B*Real.sqrt (w m))*crossoverDefectSetSum (l m+1) (s m)
  have hLW : ∀ᶠ m in atTop, (((l m+1:ℕ):ℝ)) ≤ H*w m := by
    filter_upwards [hRatio,hWide.eventually_ge_atTop 1] with m hM hWm
    exact (div_le_iff₀ (zero_lt_one.trans_le hWm)).mp hM
  have hMajor := (tendsto_crossoverDefectSetSum_weighted w (fun m ↦ l m+1) hWide
    hH.le hB.le (zero_le_one.trans hP) hb hLW d 1).const_mul A
  have hg : Tendsto g atTop (𝓝 0) := by
    have hTop : Tendsto (fun m ↦ A*w m^d*Real.exp (B*Real.sqrt (w m))*
      crossoverDefectSetSum (l m+1) ((P*w m)*Real.exp (-b*w m))) atTop (𝓝 0) := by
      simpa only [pow_one,mul_zero,mul_assoc] using hMajor
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop ?_ ?_
    · exact Eventually.of_forall fun m ↦ mul_nonneg (by unfold w; positivity)
        (crossoverDefectSetSum_nonneg _ (by unfold s; positivity))
    · filter_upwards [hWide.eventually_ge_atTop 1] with m hm
      have hS : s m ≤ (P*w m)*Real.exp (-b*w m) := by
        unfold s
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (zero_le_one.trans hP) hm) (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by unfold w; positivity)
      unfold crossoverDefectSetSum
      exact Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (by unfold s; positivity) hS _
  have hg' : Tendsto (fun m ↦ ENNReal.ofReal (g m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hWide.eventually hBound,hL.eventually_ge_atTop 2,hRatio,
    hWide.eventually_ge_atTop 1] with m hm hl hR hw
  have hwN : 0 < W m := by exact_mod_cast (zero_lt_one.trans_le hw)
  let n := l m
  let Z := ginibreFrameTangentFreePartition (k+1) n (q m) (W m)
  let S := {y : X[k,n] | crossoverPositiveDefectSet r y ≠ ∅}
  let T (u : U[k,n]) := (ginibreFrameSuccessiveClosure n (k+1)
    (ginibreFrameTangentFreeCoordinates u)).1
  let F := crossoverPositiveClosedHaarWeight (k := k) (n := n) (W m) (q m)
  let Q (u : U[k,n]) := ENNReal.ofReal (Real.exp (-w m*ginibreFrameExactClosedRemainder (q m) u))
  let ν := ginibreFrameQuadraticTangentMeasure k n (q m) (W m)
  let G := (ginibreFrameClippingBox (k := k) (n := n) ε)ᶜ
  have hG : G ⊆ T ⁻¹' S := by
    intro u hu
    by_contra! hb
    apply hu
    intro i p
    change ¬ (crossoverPositiveDefectSet r (T u) ≠ ∅) at hb
    have hZero : crossoverPositiveDefectSet r (T u) = ∅ := not_not.mp hb
    have hi : ‖ginibreFrameCloseCoordinates (T u) i‖ ≤ r := by
      by_contra! hh
      have hMem : i ∈ crossoverPositiveDefectSet r (T u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      rw [hZero] at hMem
      exact Finset.notMem_empty _ hMem
    exact hChart _ hi p
  have hS : MeasurableSet S := (measurableSet_crossoverPositiveDefectSector r ∅).compl
  have hTail : (∫⁻ y in S, F y) ≤ ENNReal.ofReal (g m)*Z := by
    have h := lintegral_crossoverPositiveDefectUnion_le r F
      (measurable_crossoverPositiveClosedHaarWeight (W m) (q m))
      (a := A*w m^d*Real.exp (B*Real.sqrt (w m))) (s := s m)
      (by unfold s; positivity) (by unfold w; positivity) Z
    exact h (fun D ↦ hm n (by omega) hR (hq m) (hBulk m) D)
  have hEq := lintegral_crossoverPositiveClosedHaarWeight_on_eq_quadratic
    (W m) (hq m) hδ hδ₁ (hBulk m) hwN hS
  change (∫⁻ y in S, F y) = Z*(∫⁻ u in T ⁻¹' S, Q u ∂ν) at hEq
  have hBound' : Z*(∫⁻ u in G, Q u ∂ν) ≤ ENNReal.ofReal (g m)*Z :=
    (mul_le_mul' le_rfl (lintegral_mono_set hG)).trans (hEq.symm.le.trans hTail)
  obtain ⟨hZ₀,hZ₁,_⟩ := ginibreFrameTangentFreeDensity (k := k+1) (n := n)
    (W := (W m:ℝ)) (hq m) hδ hδ₁ (hBulk m) (by exact_mod_cast hwN)
  have he := mul_le_mul' (a := Z⁻¹) le_rfl hBound'
  rw [mul_comm (ENNReal.ofReal (g m)) Z,← mul_assoc,← mul_assoc,
    ENNReal.inv_mul_cancel hZ₀ hZ₁,one_mul,one_mul] at he
  exact he

end NHBandPoisson
