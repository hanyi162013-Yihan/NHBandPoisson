module

public import NHBandPoisson.PoissonBufferPair
public import NHBandPoisson.PoissonPrefactorInterior

/-! Uniform concentration for the interior rows of a pinned path. The two
sign branches and both locations of a boundary pin are covered. This closes
the prefactor estimate, the two moment bounds in (4.4), and Lemma 7.1. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

open Asymptotics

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

set_option maxHeartbeats 2000000 in
theorem poisson_interior_row_tail : ProbeInteriorRowTail := by
  classical
  intro δ hδ hδ' D hD
  have hδ₁ := hδ'.le
  let s := (-1:ℝ)-2
  let Mwindow := (4:ℝ)
  let Kmax := (1:ℝ)
  have hMwindow : 0≤Mwindow := by norm_num [Mwindow]
  have hKmax : 0≤Kmax := by norm_num [Kmax]
  let J := Mwindow*(11+5*D+Real.log 9+10)+(2*Mwindow+1)*Real.log (8/δ)
  let L := 36*(2*(3:ℝ)+3)^2/δ
  let H := J+L
  let U (w : ℝ) := 8*probeBufferLoss D w
  let V (w : ℝ) := 8*Kmax^2*w*Real.exp (H*(w^((3:ℝ)/4)+w^((1:ℝ)/2)*Real.log w)-w^((9:ℝ)/10)/16)
  have hLogδ : 0≤Real.log (8/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hJ : 0≤J := by unfold J; positivity
  have hL : 0≤L := by unfold L; positivity
  have hU : U =o[atTop] (fun w : ℝ ↦ w^s) := by
    simpa [U,probeBufferLoss] using growingDensity_global_buffer_cost_isLittleO (A:=60+5*D) (c:=(1/4)/32) (by norm_num) 8 0 s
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
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually hEv,
    ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp hCast).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show (0:ℝ)<7/8 by norm_num)).comp hCast).eventually_ge_atTop 2]
    with W hW hSq hCutWide
  obtain ⟨hSmall,hW₂,hWδ,hLog,hBuffer,hWtail,η,hη₀,hη₁,hη₂⟩ := hW
  intro n _ r transverse κ q hq hq' y hy i hiRow
  let w : ℝ := W
  have hw : 0<w := zero_lt_two.trans_le hW₂
  have hW₂' : 2≤W := by exact_mod_cast hW₂
  have hδW : 16≤δ*w := by
    have := (div_le_iff₀ hδ).mp hWδ
    linarith
  have hδW₁ : 12≤δ*w := by linarith
  let εCut := w^(-(1:ℝ)/8)
  let ε := w^(-(1:ℝ)/20)
  have hε₀ : 0≤ε := by unfold ε; positivity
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
  have hεCutW : 2≤w*εCut := by
    unfold εCut
    conv_rhs => arg 1; rw [← Real.rpow_one w]
    rw [← Real.rpow_add hw,show 1+(-(1:ℝ)/8)=7/8 by norm_num]
    exact hCutWide
  let B := growingDensityPinnedBufferLength W
  have hBUp : (B:ℝ)≤w^((1:ℝ)/2) := Nat.floor_le (by positivity)
  have hB : 0<B := by
    have h : w^((1:ℝ)/2)<(B:ℝ)+1 := Nat.lt_floor_add_one _
    have h16 : 16≤w^((1:ℝ)/2) := hSq
    exact_mod_cast (show (0:ℝ)<B by linarith only [h,h16])
  obtain ⟨E,F,hEC,hFC,hE,hF,hWidth,hInside⟩ :=
    exists_probe_buffers i r B rfl hB hiRow.1.2 hiRow.1.1 hiRow.2.1
  have hi := hInside i (Nat.sub_le _ _) (Nat.le_add_right _ _)
  have hEhi : (E.card:ℝ)≤Kmax*w^((1:ℝ)/2) := by rw [hEC,show Kmax=1 from rfl,one_mul]; exact hBUp
  have hFhi : (F.card:ℝ)≤Kmax*w^((1:ℝ)/2) := by rw [hFC,show Kmax=1 from rfl,one_mul]; exact hBUp
  have hWidths (e) (he : e∈E) (f) (hf : f∈F) :
      ((f.val-e.val:ℕ):ℝ)≤Mwindow*w^((1:ℝ)/2) := by
    have h : ((f.val-e.val:ℕ):ℝ)≤4*(B:ℝ) := by exact_mod_cast hWidth e he f hf
    exact h.trans (mul_le_mul_of_nonneg_left hBUp (by norm_num))
  have hMiss (A : Finset (Fin n)) (ha : ProbeOuterBuffer W r A) :=
    probeBuffer_miss_bound hW₂' r transverse κ q δ D hq hδ hq' hD hδW₁ y hy A ha
      (by omega) hLog hBuffer hSq hεCutW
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
  have h := probe_row_two_buffers hW₂' r transverse κ
    q δ D εCut ε hq hδ hq' hD hδW₁ y hy E F hE hF i hi η hηLarge hη₀ hMiss hε₀ hε₁ hεW
  exact (h.trans (add_le_add le_rfl hSum)).trans hSmall

theorem poisson_ratio_prefactor : PoissonRatioPrefactorBound :=
  poissonRatioPrefactor_of_rowTail poisson_interior_row_tail

theorem poisson_path_ratios : PoissonOpenRatioDecay ∧ PoissonOpenLocalInverseRatio :=
  poisson_path_ratios_of_prefactor poisson_ratio_prefactor

theorem poisson_lemma7_1 : PoissonOpenDerivativeMean ∧ PoissonOpenDerivativeTail :=
  poisson_lemma7_1_of_prefactor poisson_ratio_prefactor

end NHBandPoisson

