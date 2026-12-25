module

public import NHBandPoisson.PoissonPrefactorSignBranch

/-! Fixed-depth cancellation in Appendix B.4. A profile need only
satisfy a vanishing uniform error plus a geometric envelope relative
to the endpoints and the deleted row. The depth is independent of W. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem probe_fixed_interior_of_row_tail
    (hTail : ProbeFixedRowTail) {δ θ A : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hθ : θ∈Ico (0:ℝ) 1) (hA : 0≤A) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    ∃ d : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, n+1≤W^2 → ∀ q∈Icc 0 (1-δ),
      ∀ (r : Fin (n+1)) (y : Fin n → ℝ),
      (∀ i, |y i| ≤ f W + A*θ^growingDensityPinBondDepth r i) →
      ∀ i, d≤growingDensityPinBondDepth r i → ∀ b,
        |growingDensityPinnedBranchLogScore W r b q y i| ≤ 1/64 := by
  obtain ⟨k,B,ε,hε,hS⟩ := exists_probeBranch_sign_score hTail (sub_pos.mpr hδ')
    (by linarith) (show 0≤1+A by positivity)
  have hDecay := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1 hθ.2).const_mul A
  rw [mul_zero] at hDecay
  obtain ⟨R,hR⟩ := (hDecay.eventually_le_const (half_pos hε)).exists
  refine ⟨2*growingDensityPinnedBufferLength B+k+R+4,?_⟩
  filter_upwards [hS,hf.eventually_le_const zero_lt_one,hf.eventually_le_const (half_pos hε)]
    with W hS hw hs n hn q hq r y hy e he branch
  cases n with
  | zero => exact Fin.elim0 e
  | succ m =>
    have hyD (u : Fin (m+1)) : |y u|≤1+A := by
      refine (hy u).trans (add_le_add hw ?_)
      exact mul_le_of_le_one_right hA (pow_le_one₀ hθ.1 hθ.2.le)
    have hyε (u : Fin (m+1)) (hu : R≤growingDensityPinBondDepth r u) : |y u|≤ε := by
      have hg := (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hθ.1 hθ.2.le hu) hA).trans hR
      exact (hy u).trans ((add_le_add hs hg).trans_eq (add_halves _))
    unfold growingDensityPinBondDepth pathBondDepth at he
    let i : Fin m := ⟨e.val-1,by omega⟩
    let j : Fin m := ⟨e.val,by omega⟩
    have hij : i.succ=j.castSucc := Fin.ext (by simp only [Fin.val_succ,Fin.val_castSucc,i,j]; omega)
    have hei : i.succ=e := Fin.ext (by simp only [Fin.val_succ,i]; omega)
    have hPad (l : Fin m) (h : l=i ∨ l=j) : k≤l.val ∧ l.val+k<m := by
      rcases h with h|h <;> subst l <;> simp only [i,j] <;> omega
    rw [← hei]
    refine hS q hq m hn branch r i j hij hPad y hyD ?_
    intro l h u hu hu'
    have h₁ : e.val ≤ l.val+1 ∧ l.val ≤ e.val := by
      rcases h with h|h <;> subst l <;> simp only [i,j] <;> omega
    have hu₁ : ProbeInteriorRow B r u.succ.castSucc := by
      simp only [ProbeInteriorRow,Fin.val_castSucc,Fin.val_succ,ne_eq,Fin.ext_iff]
      omega
    have hu₂ : ProbeInteriorRow B r u.succ.succ := by
      simp only [ProbeInteriorRow,Fin.val_succ,ne_eq,Fin.ext_iff]
      omega
    refine ⟨hu₁,hu₂,hyε _ ?_,hyε _ ?_⟩ <;>
      simp only [growingDensityPinBondDepth,pathBondDepth,Fin.val_castSucc,Fin.val_succ] <;> omega

/-- A fixed layer, in place of a layer of width W, in the drift estimate. -/
def ProbeFixedFlatScore : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∃ d : ℕ, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, 0<n → n+1 ≤ W^2 → ∀ q ∈ Icc (0:ℝ) (1-δ),
    ∀ r : Fin (n+1), ∀ y : Fin n → ℝ,
      (∀ i, |y i| ≤ 24002/δ * probeIncrementScale W +
        Real.log 20 * probeLayerDecay δ ^ growingDensityPinBondDepth r i) →
      ∀ i, d ≤ growingDensityPinBondDepth r i → ∀ b,
        |growingDensityPinnedBranchLogScore W r b q y i| ≤ 1/32

theorem probe_fixed_flat_score_of_row_tail (hTail : ProbeFixedRowTail) : ProbeFixedFlatScore := by
  intro δ hδ hδ'
  have ht : Tendsto (fun W : ℕ ↦ probeIncrementScale W) atTop (𝓝 0) := by
    have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
    refine squeeze_zero' ?_ probe_width_increment ?_
    · exact Eventually.of_forall fun W ↦ by unfold probeIncrementScale openPathLogCubeCutoff; positivity
    · simpa only [Function.comp_def,neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).comp hCast
  have hf := ht.const_mul (24002/δ)
  rw [mul_zero] at hf
  obtain ⟨d,h⟩ := probe_fixed_interior_of_row_tail hTail hδ hδ' (probeLayerDecay_bounds hδ)
    (Real.log_nonneg (by norm_num : (1:ℝ)≤20)) hf
  refine ⟨d,?_⟩
  filter_upwards [h] with W hW n _ hn q hq r y hy e he b
  exact (hW n hn q hq r y hy e he b).trans (by norm_num)

end NHBandPoisson
