module

public import NHBandPoisson.RevisedOpenIteration
public import NHBandPoisson.PathBoundaryBarrier

/-! Pointwise forms of the energy bound in the two geometries. A
cycle admits arbitrarily many iterations with no terminal vertex. -/

@[expose] public noncomputable section

open Filter Finset
open scoped Topology

namespace NHBandPoisson.RevisedOpen

variable {C ε : ℝ} {W n : ℕ}

theorem rounding_eventually (hε : 0<ε) (C : ℝ) :
    ∀ᶠ W : ℕ in atTop,costFactor C*Real.log (2*(W:ℝ))≤ε*W := by
  have hw : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (hw.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul (costFactor C*2)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε,eventually_gt_atTop 0] with W hW h₀
  change costFactor C*2*(Real.log (2*(W:ℝ))/(2*(W:ℝ)))<ε at hW
  rw [← mul_div_assoc,mul_right_comm,show costFactor C*Real.log (2*(W:ℝ))*2=
    2*(costFactor C*Real.log (2*(W:ℝ))) by ring,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)] at hW
  exact ((div_lt_iff₀ (by positivity)).mp hW).le

theorem energyConstant_one (hC : 0≤C) (hε : 0<ε) : 1≤energyConstant C ε := by
  apply one_le_mul_of_one_le_of_one_le
  · unfold costFactor; linarith
  · linarith [contraction_pos hC hε]

theorem Controlled.point {I : Type*} [Fintype I] [DecidableEq I] {P : I → I → Prop}
    [DecidableRel P] {D : Finset I} {e : I → ℝ}
    (h : Controlled P W D C ε e) (hc : Chain P D)
    (he : ∀ i,0≤e i) (hε : 0<ε) (hε' : ε≤1) (hC : 0≤C)
    (hw : costFactor C*Real.log (2*(W:ℝ)) ≤ ε*W) (hl : 0≤Real.log (2*(W:ℝ)))
    (d : I → ℕ) (hd : ∀ i∈D,d i=0) (hd' : ∀ i j,P i j → d i≤d j+1) (i : I) :
    e i≤energyConstant C ε * (Real.log (2*(W:ℝ))+decay C ε^(d i)*W) := by
  have hh := h.iterate hc he hε hε' hC hw hl (singleton_nonempty i) (hc.single i) d hd hd'
    (d i) (by simp)
  rw [sum_singleton,card_singleton,Nat.cast_one] at hh
  have ha := contraction_pos hC hε
  have hK : 0≤costFactor C := by unfold costFactor; positivity
  have hb := pow_nonneg (decay_unit hC hε).1.le (d i)
  refine hh.trans ?_
  rw [energyConstant,mul_assoc (costFactor C)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha.le (mul_nonneg hb
    (Nat.cast_nonneg (α:=ℝ) W))]) hK

theorem Controlled.ring [NeZero n] {e : Fin n → ℝ}
    (h : Controlled Adjacent W ∅ C ε e) (he : ∀ i,0≤e i)
    (hε : 0<ε) (hε' : ε≤1) (hC : 0≤C)
    (hw : costFactor C*Real.log (2*(W:ℝ)) ≤ ε*W) (hl : 0≤Real.log (2*(W:ℝ))) (i : Fin n) :
    e i ≤ energyConstant C ε*Real.log (2*(W:ℝ)) := by
  obtain ⟨hp,hp'⟩ := decay_unit hC hε
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp').mul_const (W:ℝ)).const_add
    (Real.log (2*(W:ℝ)))).const_mul (energyConstant C ε)
  rw [zero_mul,add_zero] at ht
  exact ge_of_tendsto' ht fun m ↦ h.point ring_chain he hε hε' hC hw hl (fun _ ↦ m)
    (by simp) (by simp) i

theorem Controlled.path {e : Fin (n+1) → ℝ}
    (h : Controlled OpenAdjacent W (pathEnds n) C ε e) (hn : 3≤n+1) (he : ∀ i,0≤e i)
    (hε : 0<ε) (hε' : ε≤1) (hC : 0≤C)
    (hw : costFactor C*Real.log (2*(W:ℝ)) ≤ ε*W) (hl : 0≤Real.log (2*(W:ℝ))) (i : Fin (n+1)) :
    e i ≤ energyConstant C ε*(Real.log (2*(W:ℝ))+decay C ε^pathBondDepth i*W) := by
  apply h.point (open_chain hn) he hε hε' hC hw hl pathBondDepth
  · intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · simp [pathBondDepth]
    · rw [mem_singleton.mp h']
      simp [pathBondDepth]
  · intro j k hjk
    unfold pathBondDepth
    rcases hjk with rfl|h'|h' <;> omega

end NHBandPoisson.RevisedOpen
