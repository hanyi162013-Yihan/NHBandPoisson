module

public import NHBandPoisson.GrowingDensityPinnedTableScale

/-! The fixed-sign bad-row probability decays faster than any power
for the manuscript buffer and window sizes. -/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem growingDensity_width_mul_rpow_sq {w a : ℝ} (hw : 0<w) :
    w*(w^a)^2=w^(1+2*a) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hw.le]
  conv_lhs => arg 1; rw [← Real.rpow_one w]
  rw [← Real.rpow_add hw,show a*((2:ℕ):ℝ)=2*a by push_cast; ring]

private theorem eventually_growingDensity_cutTolerance {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ w : ℝ in atTop, ∃ η : ℕ, w*w^(-(1:ℝ)/8)+1≤(η:ℝ) ∧
      (η:ℝ)≤3*w^((7:ℝ)/8) ∧ 24*(η:ℝ)≤δ*w := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).eventually_ge_atTop (72/δ)] with w hw hUp
  have hw₀ : 0<w := zero_lt_one.trans_le hw
  let f := w^((7:ℝ)/8)
  let η := Nat.ceil (f+1)
  have hf : 1≤f := Real.one_le_rpow hw (by norm_num)
  have hCut : w*w^(-(1:ℝ)/8)=f := by
    unfold f
    conv_lhs => arg 1; rw [← Real.rpow_one w]
    rw [← Real.rpow_add hw₀]
    norm_num
  have hW : w^((1:ℝ)/8)*f=w := by
    unfold f
    rw [← Real.rpow_add hw₀,show (1:ℝ)/8+7/8=1 by norm_num,Real.rpow_one]
  have hη : (η:ℝ)≤3*f := by
    have h := Nat.ceil_lt_add_one (show 0≤f+1 by positivity)
    change (η:ℝ)<f+1+1 at h
    linarith only [h,hf]
  refine ⟨η,by rw [hCut]; exact Nat.le_ceil _,hη,?_⟩
  have hδ' := (div_le_iff₀ hδ).mp hUp
  calc
    _ ≤ 72*f := by linarith only [hη]
    _ ≤ (w^((1:ℝ)/8)*δ)*f := mul_le_mul_of_nonneg_right hδ' (by positivity)
    _ = _ := by rw [mul_right_comm,hW,mul_comm]

theorem eventually_growingDensityPinnedFixedSignTable_badRow_le_all_powers
    (δ D M Kmin Kmax Mwindow s : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1)
    (hD : 0≤D) (hM : 0≤M) (hKmin : 0<Kmin) (hKmax : 0≤Kmax) (hMwindow : 0≤Mwindow) :
    ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, ((n+1:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) →
      ∀ (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
      0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
      ∀ E F : Finset (Fin n), (∀ e∈E, e.castSucc≠r) → (∀ f∈F, f.castSucc≠r) →
      Kmin*(W:ℝ)^((1:ℝ)/2)≤(E.card:ℝ) → Kmin*(W:ℝ)^((1:ℝ)/2)≤(F.card:ℝ) →
      (E.card:ℝ)≤Kmax*(W:ℝ)^((1:ℝ)/2) → (F.card:ℝ)≤Kmax*(W:ℝ)^((1:ℝ)/2) →
      (∀ e∈E, ∀ f∈F, ((f.val-e.val:ℕ):ℝ)≤Mwindow*(W:ℝ)^((1:ℝ)/2)) →
      ∀ i : Fin (n+1), (∀ e∈E, ∀ f∈F, i∈growingDensityPinnedWindowBetween e f) →
      (∑ z∈growingDensityPinnedFeasibleTables W r,
        if kernelReferenceRowBad W q ((W:ℝ)^(-(1:ℝ)/20)) (kernelReferenceRowsOfTable z i)
        then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤ (W:ℝ)^s := by
  classical
  let G := M*(11+5*D+Real.log (54/δ)+10)+2*Real.log 3
  let J := Mwindow*(11+5*D+Real.log 9+10)+(2*Mwindow+1)*Real.log (8/δ)
  let L := 36*(2*(3:ℝ)+3)^2/δ
  let H := J+L
  let U (w : ℝ) := 2*Real.exp (G*(w*Real.log w^2)-(Kmin/32)*w^((5:ℝ)/4))
  let V (w : ℝ) := 8*Kmax^2*w*Real.exp (H*(w^((3:ℝ)/4)+w^((1:ℝ)/2)*Real.log w)-w^((9:ℝ)/10)/16)
  have hLogδ : 0≤Real.log (8/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hJ : 0≤J := by unfold J; positivity
  have hL : 0≤L := by unfold L; positivity
  have hU : U =o[atTop] (fun w : ℝ ↦ w^s) := by
    simpa [U] using growingDensity_global_buffer_cost_isLittleO (A:=G) (c:=Kmin/32) (by positivity) 2 0 s
  have hV : V =o[atTop] (fun w : ℝ ↦ w^s) := by
    simpa [V,div_eq_mul_inv,mul_comm _ (16:ℝ)⁻¹] using
      growingDensity_local_window_cost_isLittleO (A:=H) (c:=1/16) (by norm_num) (8*Kmax^2) 1 s
  have hSmall : ∀ᶠ w : ℝ in atTop, U w+V w≤w^s := by
    filter_upwards [(hU.add hV).bound (show (0:ℝ)<1 by norm_num),eventually_gt_atTop (0:ℝ)] with w h hw
    have hh : |U w+V w|≤w^s := by
      simpa [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hw s)] using h
    exact (le_abs_self _).trans hh
  have hEv : ∀ᶠ w : ℝ in atTop,
      U w+V w≤w^s ∧ 2≤w ∧ 16/δ≤w ∧ 1≤Real.log w ∧
      32*Real.log 8≤w^((3:ℝ)/4) ∧ 2≤w^((19:ℝ)/20) ∧
      (∃ η : ℕ, w*w^(-(1:ℝ)/8)+1≤(η:ℝ) ∧ (η:ℝ)≤3*w^((7:ℝ)/8) ∧ 24*(η:ℝ)≤δ*w) := by
    filter_upwards [hSmall,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (16/δ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      (tendsto_rpow_atTop (show (0:ℝ)<3/4 by norm_num)).eventually_ge_atTop (32*Real.log 8),
      (tendsto_rpow_atTop (show (0:ℝ)<19/20 by norm_num)).eventually_ge_atTop 2,
      eventually_growingDensity_cutTolerance hδ] with w h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hEv] with W hW
  obtain ⟨hSmall,hW₂,hWδ,hLog,hBuffer,hWtail,η,hη₀,hη₁,hη₂⟩ := hW
  intro n hPath r transverse κ q hq hq' y hy E F hE hF hElo hFlo hEhi hFhi hWidths i hi
  let w : ℝ := W
  have hw : 0<w := zero_lt_two.trans_le hW₂
  have hW₂' : 2≤W := by exact_mod_cast hW₂
  have hδW : 16≤δ*w := by
    have := (div_le_iff₀ hδ).mp hWδ
    linarith
  have hδW₁ : 12≤δ*w := by linarith
  let εCut := w^(-(1:ℝ)/8)
  let ε := w^(-(1:ℝ)/20)
  have hεCut₀ : 0≤εCut := by unfold εCut; positivity
  have hε₀ : 0≤ε := by unfold ε; positivity
  have hεCut₁ : εCut≤2 := (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1≤w) (by norm_num)).trans (by norm_num)
  have hε₁ : ε≤2 := (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1≤w) (by norm_num)).trans (by norm_num)
  have hεW : 2≤w*ε := by
    unfold ε
    conv_rhs => arg 1; rw [← Real.rpow_one w]
    rw [← Real.rpow_add hw,show 1+(-(1:ℝ)/20)=19/20 by norm_num]
    exact hWtail
  have hTailScale : w*ε^2=w^((9:ℝ)/10) := by
    unfold ε
    rw [growingDensity_width_mul_rpow_sq hw,show 1+2*(-(1:ℝ)/20)=9/10 by norm_num]
  have hηLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3 := by
    let a := W-kernelBalancedLevel W q
    let b := a/3
    have ha := kernelBalancedUnforced_ge (show 0<W by omega) hq hδ hq'
    have hb : a≤3*b+2 := by dsimp only [b]; omega
    have hb' : (a:ℝ)≤3*(b:ℝ)+2 := by exact_mod_cast hb
    exact_mod_cast (show 2*(η:ℝ)+2≤(b:ℝ) by linarith only [ha,hb',hη₂,hδW])
  have hGlobal := growingDensityPinnedFixedSignComparisonExponent_le_scale hW₂' δ D M
    hδ hδ₁ hD hM hLog hPath
  have hGlobalLoss :
      Real.exp (growingDensityPinnedFixedSignComparisonExponent W n δ D) *
        ((8*Real.exp (-w*εCut^2/16))^E.card+(8*Real.exp (-w*εCut^2/16))^F.card)≤U w := by
    have hE' := growingDensity_badBuffer_power_le_scale hw hBuffer hElo
    have hF' := growingDensity_badBuffer_power_le_scale hw hBuffer hFlo
    calc
      _ ≤ Real.exp (G*(w*Real.log w^2))*
          (Real.exp (-(Kmin/32)*w^((5:ℝ)/4))+Real.exp (-(Kmin/32)*w^((5:ℝ)/4))) :=
        mul_le_mul (Real.exp_le_exp.mpr hGlobal) (add_le_add hE' hF') (by positivity) (by positivity)
      _ = U w := by unfold U; rw [← two_mul,← mul_left_comm,← Real.exp_add]; ring_nf
  let T := 8*Real.exp (H*(w^((3:ℝ)/4)+w^((1:ℝ)/2)*Real.log w)-w^((9:ℝ)/10)/16)
  have hWin (e : Fin n) (he : e∈E) (f : Fin n) (hf : f∈F) :
      ((Real.exp (2*D)*(1+3*w))^(growingDensityPinnedWindowBetween e f).card /
        growingDensityPinnedWindowNormalizerLower W κ q D (growingDensityPinnedWindowBetween e f) η) *
        (8*Real.exp (-w*ε^2/16)) ≤ T := by
    let R := growingDensityPinnedWindowBetween e f
    have hCard : (R.card:ℝ)≤Mwindow*w^((1:ℝ)/2) :=
      (by exact_mod_cast growingDensityPinnedWindowBetween_card_le e f : (R.card:ℝ)≤((f.val-e.val:ℕ):ℝ)).trans
        (hWidths e he f hf)
    have hA := growingDensityPinnedWindowComparison_le (show 0<W by omega)
      κ q δ D hq hδ hq' hδW R (growingDensityPinnedWindowBetween_boundaryCard_le e f) η hη₂
    have hB := growingDensityPinnedWindowComparisonExponent_le_scale hW₂' q δ D Mwindow 3 hq hδ hq'
      hD hMwindow (by norm_num) (by linarith : 2≤δ*w) hLog R η hCard hη₁
    have hC : J*(w^((1:ℝ)/2)*Real.log w)+L*w^((3:ℝ)/4)≤H*(w^((3:ℝ)/4)+w^((1:ℝ)/2)*Real.log w) := by
      unfold H
      nlinarith only [mul_nonneg hJ (show 0≤w^((3:ℝ)/4) by positivity),
        mul_nonneg hL (mul_nonneg (by positivity : 0≤w^((1:ℝ)/2)) (zero_le_one.trans hLog))]
    have hAB := hA.trans (Real.exp_le_exp.mpr (hB.trans hC))
    refine (mul_le_mul_of_nonneg_right hAB (by positivity)).trans_eq ?_
    unfold T
    rw [show -w*ε^2/16=-(w*ε^2)/16 by ring,hTailScale,← mul_left_comm,← Real.exp_add]
    ring_nf
  have hPair : (E.card:ℝ)*(F.card:ℝ)≤Kmax^2*w := by
    calc
      _ ≤ (Kmax*w^((1:ℝ)/2))*(Kmax*w^((1:ℝ)/2)) :=
        mul_le_mul hEhi hFhi (by positivity) (by positivity)
      _ = Kmax^2*(w^((1:ℝ)/2)*w^((1:ℝ)/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hw,show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one]
  have hSum :
      (∑ e∈E,∑ f∈F,
        ((Real.exp (2*D)*(1+3*w))^(growingDensityPinnedWindowBetween e f).card /
          growingDensityPinnedWindowNormalizerLower W κ q D (growingDensityPinnedWindowBetween e f) η) *
          (8*Real.exp (-w*ε^2/16)))≤V w := by
    calc
      _ ≤ ∑ _e∈E,∑ _f∈F,T := Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hWin e he f hf
      _ = (E.card:ℝ)*(F.card:ℝ)*T := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ Kmax^2*w*T := mul_le_mul_of_nonneg_right hPair (by unfold T; positivity)
      _ = _ := by unfold T V; ring
  have h := growingDensityPinnedFixedSignTableProbability_badRow_le_twoBuffers hW₂' r transverse κ
    q δ D εCut ε hq hδ hq' hD hδW₁ y hy E F hE hF i hi η hηLarge hη₀ hεCut₀ hεCut₁ hε₀ hε₁ hεW
  exact (h.trans (add_le_add hGlobalLoss hSum)).trans hSmall

end NHBandPoisson
