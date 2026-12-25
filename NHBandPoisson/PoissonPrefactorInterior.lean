module

public import NHBandPoisson.PoissonPrefactorFlat
public import NHBandPoisson.PoissonBranchScore

/-! The logarithmic orientation windows fit inside the flat region of the
translated profile. Combining the score and translation estimates yields (4.4). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

private theorem exists_growingDensitySignWindowPadding (ρ : ℝ) (hρ : ρ∈Ico (0:ℝ) 1) :
    ∃ a>0, ∀ W : ℕ, 1≤W →
      ρ^(growingDensitySignWindowPadding a W)≤(W:ℝ)^(-(1:ℝ)/20) := by
  let θ := max ρ (1/2)
  have hθ : 0<θ := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_right _ _)
  have hθ₁ : θ<1 := max_lt hρ.2 (by norm_num)
  have hL : Real.log θ<0 := Real.log_neg hθ hθ₁
  let a := (1/20)/(-Real.log θ)
  have ha : 0<a := div_pos (by norm_num) (neg_pos.mpr hL)
  refine ⟨a,ha,fun W hW ↦ ?_⟩
  let w : ℝ := W
  let k := growingDensitySignWindowPadding a W
  have hw : 0<w := by unfold w; exact_mod_cast (zero_lt_one.trans_le hW)
  have hK : a*Real.log (2*w)≤(k:ℝ) := Nat.le_ceil _
  have hLog : Real.log w≤Real.log (2*w) := Real.log_le_log hw (by linarith)
  have hId : a*Real.log (2*w)*Real.log θ=(-(1:ℝ)/20)*Real.log (2*w) := by
    unfold a
    field_simp [hL.ne]
  calc
    _ ≤ θ^k := pow_le_pow_left₀ hρ.1 (le_max_left _ _) _
    _ = Real.exp ((k:ℝ)*Real.log θ) := by rw [Real.exp_nat_mul,Real.exp_log hθ]
    _ ≤ Real.exp (a*Real.log (2*w)*Real.log θ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hK hL.le)
    _ = Real.exp ((-(1:ℝ)/20)*Real.log (2*w)) := by rw [hId]
    _ ≤ Real.exp ((-(1:ℝ)/20)*Real.log w) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hLog (by norm_num))
    _ = _ := by rw [Real.rpow_def_of_pos hw,mul_comm]


theorem probe_width_padding (a : ℝ) (ha : 0<a) :
    ∀ᶠ W : ℕ in atTop, growingDensitySignWindowPadding a W ≤ growingDensityPinnedBufferLength W :=
  (eventually_growingDensityPinnedLogWindow_size a ha.le).mono fun _ h ↦ Nat.ceil_le.mpr h

theorem probe_width_room :
    ∀ᶠ W : ℕ in atTop, 4*growingDensityPinnedBufferLength W + 10 ≤ W := by
  filter_upwards [eventually_ge_atTop (100:ℕ)] with W hW
  have h : (100:ℝ) ≤ W := by exact_mod_cast hW
  have h' : (growingDensityPinnedBufferLength W:ℝ) ≤ Real.sqrt W := by
    rw [Real.sqrt_eq_rpow]
    exact Nat.floor_le (by positivity)
  have hs := Real.sq_sqrt (Nat.cast_nonneg W : (0:ℝ)≤W)
  exact_mod_cast (show (4:ℝ)*growingDensityPinnedBufferLength W + 10 ≤ W by
    nlinarith only [hs,h,h',sq_nonneg (Real.sqrt W - 4)])

theorem probe_width_increment :
    ∀ᶠ W : ℕ in atTop, probeIncrementScale W ≤ (W:ℝ)^(-(1:ℝ)/20) := by
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_openPathLogCubeCutoff_pow_div_sqrt hCast 2).eventually_le_const
    zero_lt_one,hCast.eventually_ge_atTop (1:ℝ)] with W h hw
  have hw₀ := zero_lt_one.trans_le hw
  have hs := Real.sqrt_pos.mpr hw₀
  have h1 := (div_le_one hs).mp h
  unfold probeIncrementScale
  apply (div_le_iff₀ hs).mpr
  have hh : (Real.sqrt W) ≤ ((W:ℝ)^(-(1:ℝ)/20) * Real.sqrt W)^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hw₀,← Real.rpow_natCast,← Real.rpow_mul hw₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hw (by norm_num)
  exact le_of_sq_le_sq (h1.trans hh) (by positivity)

set_option maxHeartbeats 1400000 in
theorem probe_flatTableScore_of_tail (hTail : ProbeInteriorRowTail) : ProbeFlatTableScore := by
  intro δ hδ hδ'
  let D := 1+Real.log 20
  let N := 24002/δ+Real.log 20
  have hl : 0≤Real.log 20 := Real.log_nonneg (by norm_num)
  have ht := probeLayerDecay_bounds hδ
  obtain ⟨a,ha,C,hC,hS⟩ := exists_probeBranch_score_of_tail hTail (sub_pos.mpr hδ')
    (by linarith) D N (by unfold D; positivity) (by unfold N; positivity)
  obtain ⟨b,hb,hb'⟩ := exists_growingDensitySignWindowPadding (probeLayerDecay δ) ht
  obtain ⟨M,hM⟩ := eventually_probeIncrementScale δ
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hC0 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/40 by norm_num)).comp hCast).const_mul C
  rw [mul_zero] at hC0
  filter_upwards [hS,probe_width_padding a ha,probe_width_padding b hb,probe_width_room,
    probe_width_increment,eventually_ge_atTop M,hC0.eventually_le_const
      (show (0:ℝ)<1/32 by norm_num)] with W hS haW hbW hRoom hStep hMW hSmall
  obtain ⟨hw,_,_,hD⟩ := hM W hMW
  intro n hn hn' q hq r y hy e he branch
  cases n with
  | zero => omega
  | succ m =>
    let B := growingDensityPinnedBufferLength W
    let k := growingDensitySignWindowPadding a W
    have hyD (u : Fin (m+1)) : |y u| ≤ D := by
      refine (hy u).trans (add_le_add hD ?_)
      exact mul_le_of_le_one_right hl (pow_le_one₀ ht.1 ht.2.le)
    have hyN (u : Fin (m+1)) (hu : B ≤ growingDensityPinBondDepth r u) :
        |y u| ≤ N*(W:ℝ)^(-(1:ℝ)/20) := by
      have hg := (pow_le_pow_of_le_one ht.1 ht.2.le (hbW.trans hu)).trans (hb' W (by omega))
      unfold N
      rw [add_mul]
      exact (hy u).trans (add_le_add (mul_le_mul_of_nonneg_left hStep (by positivity))
        (mul_le_mul_of_nonneg_left hg hl))
    unfold growingDensityPinBondDepth pathBondDepth at he
    let i : Fin m := ⟨e.val-1,by omega⟩
    let j : Fin m := ⟨e.val,by omega⟩
    have hij : i.succ=j.castSucc := Fin.ext (by simp only [Fin.val_succ,Fin.val_castSucc,i,j]; omega)
    have hei : i.succ=e := Fin.ext (by simp only [Fin.val_succ,i]; omega)
    have hPad (l : Fin m) (h : l=i ∨ l=j) : k≤l.val ∧ l.val+k<m := by
      rcases h with h|h <;> subst l <;> simp only [i,j,k] <;> omega
    rw [← hei]
    refine (hS q hq m hn' branch r i j hij hPad y hyD ?_).trans ?_
    · intro l h u hu hu'
      have hk : k ≤ B := haW
      have h1 : e.val ≤ l.val+1 ∧ l.val ≤ e.val := by
        rcases h with h|h <;> subst l <;> simp only [i,j] <;> omega
      have hu1 : ProbeInteriorRow W r u.succ.castSucc := by
        simp only [ProbeInteriorRow,Fin.val_castSucc,Fin.val_succ,ne_eq,Fin.ext_iff]
        omega
      have hu2 : ProbeInteriorRow W r u.succ.succ := by
        simp only [ProbeInteriorRow,Fin.val_succ,ne_eq,Fin.ext_iff]
        omega
      refine ⟨hu1,hu2,hyN _ ?_,hyN _ ?_⟩ <;>
        simp only [growingDensityPinBondDepth,pathBondDepth,Fin.val_castSucc,Fin.val_succ,B] <;> omega
    · simpa only [Function.comp_apply,neg_div] using hSmall

theorem poissonRatioPrefactor_of_rowTail (hTail : ProbeInteriorRowTail) :
    PoissonRatioPrefactorBound :=
  poissonRatioPrefactor_of_flatTableScore (probe_flatTableScore_of_tail hTail)

theorem poisson_path_ratios_of_rowTail (hTail : ProbeInteriorRowTail) :
    PoissonOpenRatioDecay ∧ PoissonOpenLocalInverseRatio :=
  poisson_path_ratios_of_prefactor (poissonRatioPrefactor_of_rowTail hTail)

end NHBandPoisson

