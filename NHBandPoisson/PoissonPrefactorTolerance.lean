module

public import NHBandPoisson.PoissonPrefactorToleranceWindow

/-! Section 4.1. The score tends to zero uniformly in the interior for
any fixed profile envelope tending to zero with the depth, up to an
additive error tending to zero with the width. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

/-- The choice of depth is uniform over every path of length at most
W². The envelopes f and g need not be monotone. -/
theorem poisson_fixed_interior_score_tolerance {δ ε D : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hε : 0<ε) (hD : 0≤D) {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 0)) (hb : ∀ k, g k ≤ D) :
    ∃ d : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, n+1≤W^2 → ∀ q∈Icc 0 (1-δ),
      ∀ (r : Fin (n+1)) (y : Fin n → ℝ),
      (∀ i, |y i| ≤ f W + g (growingDensityPinBondDepth r i)) →
      ∀ i, d≤growingDensityPinBondDepth r i → ∀ b,
        |growingDensityPinnedBranchLogScore W r b q y i| ≤ ε := by
  obtain ⟨k,B,η,hη,hS⟩ := exists_probeBranch_sign_score_tolerance (sub_pos.mpr hδ')
    (by linarith) (show 0≤1+D by positivity) (half_pos hε)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hg.eventually_le_const (half_pos hη))
  have hTail : Tendsto (fun W : ℕ ↦ 14*(W:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (14:ℝ)
  refine ⟨2*growingDensityPinnedBufferLength B+k+R+4,?_⟩
  filter_upwards [hS,hf.eventually_le_const zero_lt_one,hf.eventually_le_const (half_pos hη),
    hTail.eventually_le_const (half_pos hε)] with W hS hw hs ht n hn q hq r y hy e he branch
  cases n with
  | zero => exact Fin.elim0 e
  | succ m =>
    have hyD (u : Fin (m+1)) : |y u|≤1+D := (hy u).trans (add_le_add hw (hb _))
    have hyη (u : Fin (m+1)) (hu : R≤growingDensityPinBondDepth r u) : |y u|≤η :=
      (hy u).trans ((add_le_add hs (hR _ hu)).trans_eq (add_halves _))
    unfold growingDensityPinBondDepth pathBondDepth at he
    let i : Fin m := ⟨e.val-1,by omega⟩
    let j : Fin m := ⟨e.val,by omega⟩
    have hij : i.succ=j.castSucc := Fin.ext (by simp only [Fin.val_succ,Fin.val_castSucc,i,j]; omega)
    have hei : i.succ=e := Fin.ext (by simp only [Fin.val_succ,i]; omega)
    have hPad (l : Fin m) (h : l=i ∨ l=j) : k≤l.val ∧ l.val+k<m := by
      rcases h with h|h <;> subst l <;> simp only [i,j] <;> omega
    rw [← hei]
    refine (hS q hq m hn branch r i j hij hPad y hyD ?_).trans
      ((add_le_add le_rfl ht).trans_eq (add_halves _))
    intro l h u hu hu'
    have h₁ : e.val ≤ l.val+1 ∧ l.val ≤ e.val := by
      rcases h with h|h <;> subst l <;> simp only [i,j] <;> omega
    refine ⟨?_,?_,hyη _ ?_,hyη _ ?_⟩ <;>
      simp only [ProbeInteriorRow,growingDensityPinBondDepth,pathBondDepth,
        Fin.val_castSucc,Fin.val_succ,ne_eq,Fin.ext_iff] <;> omega

/-- The flatness bound used by the two-branch logarithmic drift,
with the per-bond tolerance selected before the depth and the width. -/
def ProbeFixedFlatScoreTolerance (ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∃ d : ℕ, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, 0<n → n+1 ≤ W^2 → ∀ q ∈ Icc (0:ℝ) (1-δ),
    ∀ r : Fin (n+1), ∀ y : Fin n → ℝ,
      (∀ i, |y i| ≤ 24002/δ * probeIncrementScale W +
        Real.log 20 * probeLayerDecay δ ^ growingDensityPinBondDepth r i) →
      ∀ i, d ≤ growingDensityPinBondDepth r i → ∀ b,
        |growingDensityPinnedBranchLogScore W r b q y i| ≤ ε

theorem poisson_fixed_flat_score_tolerance {ε : ℝ} (hε : 0<ε) : ProbeFixedFlatScoreTolerance ε := by
  intro δ hδ hδ'
  have ht : Tendsto (fun W : ℕ ↦ probeIncrementScale W) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ probe_width_increment ?_
    · exact Eventually.of_forall fun W ↦ by unfold probeIncrementScale openPathLogCubeCutoff; positivity
    · simpa only [Function.comp_def,neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).comp
          (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨h₀,h₁⟩ := probeLayerDecay_bounds hδ
  have hf := ht.const_mul (24002/δ)
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul (Real.log 20)
  rw [mul_zero] at hf hg
  have hD := Real.log_nonneg (by norm_num : (1:ℝ)≤20)
  obtain ⟨d,h⟩ := poisson_fixed_interior_score_tolerance hδ hδ' hε hD hf hg
    (fun _ ↦ mul_le_of_le_one_right hD (pow_le_one₀ h₀ h₁.le))
  refine ⟨d,?_⟩
  filter_upwards [h] with W hW n _ hn q hq r y hy
  exact hW n hn q hq r y hy

end NHBandPoisson
