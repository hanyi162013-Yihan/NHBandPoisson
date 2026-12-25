module

public import NHBandPoisson.GrowingDensityPinnedTableTypical

/-! Equation gd-table in a logarithmic neighborhood of the pin,
with a failure probability bounded by every inverse power of the width. -/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped BigOperators Topology

namespace NHBandPoisson

def growingDensityPinnedLogWindow {n : ℕ} (C : ℝ) (W : ℕ) (r : Fin (n+1)) :
    Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i ↦ |(i.val:ℝ)-(r.val:ℝ)|≤C*Real.log (2*(W:ℝ)))

def growingDensityPinnedFlatRow {n : ℕ} (W : ℕ) (q ε : ℝ) (x : KernelFullTable n)
    (i : Fin (n+1)) : Prop :=
  ∀ j, OpenAdjacent i j →
    |(x.1 i:ℝ)/(W:ℝ)-q|+|(x.2 i j:ℝ)/(W:ℝ)-(1-q)/3|≤ε

noncomputable instance {n : ℕ} (W : ℕ) (q ε : ℝ) (x : KernelFullTable n) (i : Fin (n+1)) :
    Decidable (growingDensityPinnedFlatRow W q ε x i) := by
  unfold growingDensityPinnedFlatRow
  infer_instance

theorem growingDensityPinnedFlatRow_of_good {n W : ℕ} (hW : 0<W) (q ε : ℝ)
    (x : KernelFullTable n) (i : Fin (n+1))
    (hGood : ¬kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x i)) :
    growingDensityPinnedFlatRow W q (2*ε) x i := by
  intro j hj
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have h : |(x.1 i:ℝ)-(W:ℝ)*q|≤(W:ℝ)*ε := le_of_not_gt fun h' ↦ hGood (Or.inl h')
  have hL : |(x.1 i:ℝ)/(W:ℝ)-q|≤ε := by
    rw [show (x.1 i:ℝ)/(W:ℝ)-q=((x.1 i:ℝ)-(W:ℝ)*q)/(W:ℝ) by field_simp [hW'.ne'],
      abs_div,abs_of_pos hW']
    exact (div_le_iff₀ hW').mpr (by linarith only [h])
  have hB := growingDensityPinnedGoodRow_mark_close hW x i j hj hGood
  linarith only [hL,hB]

theorem eventually_growingDensityPinnedLogWindow_size (C : ℝ) (hC : 0≤C) :
    ∀ᶠ W : ℕ in atTop, C*Real.log (2*(W:ℝ))≤(growingDensityPinnedBufferLength W:ℝ) := by
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hEv := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).const_mul_left C).bound
    (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [hCast.eventually hEv,hCast.eventually_ge_atTop (4:ℝ)] with W h hW
  let w : ℝ := W
  let b := w^((1:ℝ)/2)
  let B := growingDensityPinnedBufferLength W
  have hw : 0<w := by linarith
  have hb : 2≤b := by
    have h4 : (4:ℝ)^((1:ℝ)/2)=2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    exact h4 ▸ Real.rpow_le_rpow (by norm_num : (0:ℝ)≤4) hW (by norm_num : (0:ℝ)≤1/2)
  have hB : b<(B:ℝ)+1 := Nat.lt_floor_add_one _
  have hL : 0≤Real.log w := Real.log_nonneg (by linarith)
  have h' : C*Real.log w≤(1/4)*b := by
    change ‖C*Real.log w‖≤(1/4)*‖b‖ at h
    rw [Real.norm_of_nonneg (mul_nonneg hC hL),Real.norm_of_nonneg (show 0≤b by positivity)] at h
    exact h
  have hL2 : Real.log 2≤Real.log w := Real.log_le_log (by norm_num) (by linarith)
  have hMul := mul_le_mul_of_nonneg_left hL2 hC
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hw.ne']
  nlinarith only [h',hMul,hB,hb]

theorem eventually_growingDensityPinnedLogWindow_flat_le_all_powers
    (δ D M C s : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) (hD : 0≤D) (hM : 0≤M) (hC : 0≤C) :
    ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, ((n+1:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) →
      ∀ (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
      0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
      2*growingDensityPinnedBufferLength W≤r.val →
      r.val+2*growingDensityPinnedBufferLength W≤n →
      (∑ z∈growingDensityPinnedFeasibleTables W r,
        if ∃ i∈growingDensityPinnedLogWindow C W r,
          ¬growingDensityPinnedFlatRow W q (2*(W:ℝ)^(-(1:ℝ)/20)) z i
        then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0)≤(W:ℝ)^s := by
  classical
  have hMain := eventually_growingDensityPinnedFixedSignTable_anyBadRow_le_all_powers δ D M s hδ hδ₁ hD hM
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hMain,eventually_growingDensityPinnedLogWindow_size C hC,
    eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (12/δ)] with W hMain hLog hW hδW
  intro n hPath r transverse κ q hq hq' y hy hL hR
  let T := growingDensityPinnedLogWindow C W r
  let ε := (W:ℝ)^(-(1:ℝ)/20)
  have hδW' : 12≤δ*(W:ℝ) := by
    have := (div_le_iff₀ hδ).mp hδW
    linarith
  have hT (i : Fin (n+1)) (hi : i∈T) :
      r.val-growingDensityPinnedBufferLength W ≤ i.val ∧ i.val ≤ r.val+growingDensityPinnedBufferLength W := by
    have ht : |(i.val:ℝ)-(r.val:ℝ)|≤C*Real.log (2*(W:ℝ)) := (Finset.mem_filter.mp hi).2
    have hh := abs_le.mp (ht.trans hLog)
    have h' : r.val ≤ i.val+growingDensityPinnedBufferLength W := by
      exact_mod_cast (show (r.val:ℝ)≤(i.val:ℝ)+(growingDensityPinnedBufferLength W:ℝ) by linarith only [hh.1])
    have h'' : i.val≤r.val+growingDensityPinnedBufferLength W := by
      exact_mod_cast (show (i.val:ℝ)≤(r.val:ℝ)+(growingDensityPinnedBufferLength W:ℝ) by linarith only [hh.2])
    exact ⟨by omega,h''⟩
  refine le_trans ?_ (hMain n hPath r transverse κ q hq hq' y hy hL hR T hT)
  apply Finset.sum_le_sum
  intro z hz
  let p := growingDensityPinnedFixedSignTableProbability W r transverse κ q y z
  have hp : 0≤p := (growingDensityPinnedFixedSignTableProbability_bounds hW r transverse κ q δ D
    hq hδ hq' hδW' hD y hy z hz).1
  change (if ∃ i∈T,¬growingDensityPinnedFlatRow W q (2*ε) z i then p else 0)≤
    (if ∃ i∈T,kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i) then p else 0)
  by_cases h : ∃ i∈T,¬growingDensityPinnedFlatRow W q (2*ε) z i
  · obtain ⟨i,hi,hBad⟩ := h
    have hn : kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i) := by
      by_contra hg
      exact hBad (growingDensityPinnedFlatRow_of_good (by omega) q ε z i hg)
    rw [ite_eq_left ⟨i,hi,hBad⟩,ite_eq_left ⟨i,hi,hn⟩]
  · rw [ite_eq_right h]
    split <;> simp [hp]

end NHBandPoisson
