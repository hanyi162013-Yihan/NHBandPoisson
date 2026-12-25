module

public import NHBandPoisson.CrossoverSchurPinBulkOrbitalSector
public import NHBandPoisson.CrossoverSourcePositiveDefectTail
public import NHBandPoisson.CrossoverPositiveFrameActionLimit

/-! The off-chart mass of the translated source tends to zero after
integrating the full complex upper pin, uniformly in the bulk center
within a fixed interior disk. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "Y[" l "]" => (Fin l → HermitianMatrixCoordinates 2)

theorem crossoverSchurPinMicroScale_mark_sq {l W : ℕ} (hW : 0<W) (z : ℂ) :
    (W:ℝ)*(l+1:ℝ)*(|crossoverSchurPinMicroScale l W| * ‖z‖)^2=‖z‖^2 := by
  rw [mul_pow,sq_abs,← mul_assoc,crossoverSchurPinMicroScale_sq hW,one_mul]

theorem tendsto_crossoverSchurPinMicroScale (l W : ℕ → ℕ)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) :
    Tendsto (fun n ↦ crossoverSchurPinMicroScale (l n) (W n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ (W n:ℝ)*(l n+1:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_right (Nat.cast_nonneg _) ?_) hWide
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)

theorem tendsto_crossoverSchurPinBulkOrbitalHaarWeight_offChart
    {δ η τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hη : 0<η) (hτ : 0<τ)
    (a : ℕ → ℂ) (hBulk : ∀ n, ‖a n‖^2≤1-δ) (z : ℂ)
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let Z n := ginibreFrameTangentFreePartition 2 (l n) (q n) (W n)
    let E (n : ℕ) := {y : Y[l n] | crossoverSourcePositiveHaarChartBack y ∉ ginibreFrameClippingBox η}
    Tendsto (fun n ↦ (Z n)⁻¹*(∫⁻ y in E n, crossoverSchurPinBulkOrbitalHaarWeight (l n) (W n) (a n) z y)) atTop (𝓝 0) := by
  intro q Z E
  obtain ⟨V,hV,he,hVr,hRatioV⟩ := exists_critical_width_predecessor l W hWide hRatio
  let H := τ+1
  have hH : 0<H := by dsimp [H]; positivity
  have hRV := hRatioV.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)
  obtain ⟨ρ,m,θ,A,D,P,b,hρ,hm,hθ,hA,hD,hP,hb,hClip,hEnv⟩ :=
    exists_crossoverSourcePositiveTranslatedHaar_relative_envelope 1 hδ hδ' hH (sq_nonneg ‖z‖) hη
  let d := Fintype.card (GinibreHermitianComponent 2)
  let v n := (V n:ℝ)
  let t n := P*Real.exp (-b*v n)
  let g n := A*v n^d*Real.exp (D*Real.sqrt (v n))*crossoverDefectSetSum (l n+1) (t n)
  let K := (Real.pi/(θ/2))*Real.exp (32*‖z‖^2)
  have hK : 0<K := mul_pos (div_pos Real.pi_pos (half_pos hθ)) (Real.exp_pos _)
  have hLW : ∀ᶠ n in atTop, (((l n+1:ℕ):ℝ)) ≤ H*v n := by
    filter_upwards [hRV] with n hn
    have hv : 0<(V n:ℝ) := by exact_mod_cast hV n
    simpa only [Nat.cast_add,Nat.cast_one] using (div_le_iff₀ hv).mp hn
  have hMajor := tendsto_crossoverDefectSetSum_weighted v (fun n ↦ l n+1) hVr hH.le hD.le
    (zero_le_one.trans hP) hb hLW d 1
  have hg : Tendsto g atTop (𝓝 0) := by
    have hTop : Tendsto (fun n ↦ A*v n^d*Real.exp (D*Real.sqrt (v n))*
        crossoverDefectSetSum (l n+1) ((P*v n)*Real.exp (-b*v n))) atTop (𝓝 0) := by
      simpa only [pow_one,mul_zero,mul_assoc] using hMajor.const_mul A
    apply squeeze_zero' (.of_forall fun n ↦ mul_nonneg (by dsimp [v]; positivity)
      (crossoverDefectSetSum_nonneg _ (by dsimp [t]; positivity))) _ hTop
    filter_upwards [hVr.eventually_ge_atTop 1] with n hn
    apply mul_le_mul_of_nonneg_left _ (by dsimp [v]; positivity)
    apply Finset.sum_le_sum
    intro S _
    apply pow_le_pow_left₀ (by dsimp [t]; positivity)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hP) hn) (Real.exp_nonneg _)
  let c := ENNReal.ofReal (Real.exp (2*H))
  let C := ENNReal.ofReal K
  have hG : Tendsto (fun n ↦ (C*c)*ENNReal.ofReal (g n)) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_const_mul (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=K))
      (ENNReal.ofReal_ne_top (r:=Real.exp (2*H))))).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg)
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using ht
  let B n := |crossoverSchurPinMicroScale (l n) (W n)| * ‖z‖
  have hB₀ : Tendsto B atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using (tendsto_crossoverSchurPinMicroScale l W hWide).abs.mul_const ‖z‖
  have hSmall : ∀ᶠ n in atTop, 16*B n^2≤δ/2 :=
    ((hB₀.pow 2).const_mul 16).eventually_le_const (by simpa using half_pos hδ)
  have hLong : ∀ᶠ n in atTop, (l n+1:ℝ)⁻¹≤δ := (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hL))).eventually_le_const hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG (.of_forall fun _ ↦ zero_le)
  filter_upwards [he,hRV,hVr.eventually hEnv,hL.eventually_ge_atTop 2,hSmall,hLong] with n heN hR hE hN hS hLo
  let F := crossoverSchurPinBulkOrbitalHaarWeight (l n) (W n) (a n) z
  let J := {y : Y[l n] | crossoverSourcePositiveDefectCollarSet ρ m y≠∅}
  let Z' := ginibreFrameTangentFreePartition 2 (l n) (q n) (V n)
  have hB := crossoverSchurPinMicroScale_mark_sq (l:=l n) (hW n) z
  change (W n:ℝ)*(l n+1:ℝ)*B n^2=‖z‖^2 at hB
  have hp : (0:ℝ)<V n := by exact_mod_cast hV n
  have hRatio' : (((l n+1:ℕ):ℝ))/(V n:ℝ)≤H := by simpa only [Nat.cast_add,Nat.cast_one] using hR
  have hsize : (V n:ℝ)*(l n+1:ℝ)*B n^2 ≤ ‖z‖^2 := by
    rw [← hB]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (by rw [heN]; push_cast; linarith : (V n:ℝ)≤W n) (by positivity)
  have hKbound : 16*B n^2*((l n+1:ℝ)*2) ≤ 32*‖z‖^2 := by
    have hw1 : (1:ℝ)≤W n := by exact_mod_cast hW n
    have h := mul_le_mul_of_nonneg_right hw1 (show 0≤(l n+1:ℝ)*B n^2 by positivity)
    rw [← hB]
    linarith only [h]
  have hJ : E n ⊆ J := by
    intro y hy h
    apply hy
    apply hClip (l n) (crossoverSourcePositiveHaarChartBack y)
    rwa [crossoverSourcePositiveHaarChartBack_rightInverse]
  have hSec (D' : Finset (Fin (l n+1))) :
      (∫⁻ y, ({y : Y[l n] | crossoverSourcePositiveDefectCollarSet ρ m y=D'}).indicator F y) ≤
        ENNReal.ofReal ((K*A*v n^d*Real.exp (D*Real.sqrt (v n)))*(t n)^D'.card)*Z' := by
    obtain ⟨bnd,hbnd,hdom⟩ := hE (l n) (by omega) hRatio' (a n) (hBulk n) (B n)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hS hsize D'
    have hpoint y (hy : crossoverSourcePositiveDefectCollarSet ρ m y=D') : F y ≤ C*bnd y := by
      have hs : B n = |crossoverSchurPinMicroScale (l n) (V n+1)| * ‖z‖ := by dsimp only [B]; rw [heN]
      have hh := crossoverSchurPinBulkOrbitalHaarWeight_le_of_envelope (hV n) hθ (a n) z y (bnd y)
        (hBulk n) hLo (hs ▸ hS) (hs ▸ hdom y hy)
      rw [← heN] at hh
      exact hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hKbound) (div_pos Real.pi_pos (half_pos hθ)).le)) le_rfl)
    calc
      _ ≤ ∫⁻ y, C*bnd y := lintegral_mono (fun y ↦ by
        by_cases hy : crossoverSourcePositiveDefectCollarSet ρ m y=D'
        · rw [indicator_of_mem (show y∈{y : Y[l n] | crossoverSourcePositiveDefectCollarSet ρ m y=D'} from hy)]
          exact hpoint y hy
        · rw [indicator_of_notMem (show y∉{y : Y[l n] | crossoverSourcePositiveDefectCollarSet ρ m y=D'} from hy)]
          exact zero_le)
      _ ≤ _ := by
        rw [lintegral_const_mul' C bnd ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl hbnd).trans_eq ?_
        rw [← mul_assoc,← ENNReal.ofReal_mul hK.le]
        congr 2
        ring
  have hbAll := lintegral_crossoverSourcePositiveCollarUnion_le ρ m F (s:=t n) (A:=K*A*v n^d*Real.exp (D*Real.sqrt (v n)))
    (by dsimp [t]; positivity) (by dsimp [v]; positivity) Z' hSec
  have hnum : (∫⁻ y in E n, F y) ≤ C*ENNReal.ofReal (g n)*Z' := by
    refine (lintegral_mono_set hJ).trans (hbAll.trans_eq ?_)
    rw [← ENNReal.ofReal_mul hK.le]
    congr 2
    dsimp only [g]
    ring
  obtain ⟨h₀,h₁,_⟩ := ginibreFrameTangentFreeDensity (k:=2) (n:=l n) (W:=(W n:ℝ))
    (sq_nonneg _) hδ hδ' (hBulk n) (by exact_mod_cast hW n)
  have hZ : Z' ≤ c*Z n := by
    dsimp only [Z]
    rw [heN]
    refine (ginibreFrameTangentFreePartition_le_succ_width 2 (l n) (V n) (sq_nonneg _) hδ hδ' (hBulk n) (hV n)).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh : (l n:ℝ)/(V n:ℝ)≤H := (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans hR
    nlinarith only [hh]
  refine (mul_le_mul' le_rfl (hnum.trans (mul_le_mul' le_rfl hZ))).trans_eq ?_
  calc
    _ = ((Z n)⁻¹*Z n)*((C*c)*ENNReal.ofReal (g n)) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel h₀ h₁,one_mul]

end NHBandPoisson
