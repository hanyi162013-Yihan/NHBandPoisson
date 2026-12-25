module

public import NHBandPoisson.CrossoverRareDefectProduct
public import NHBandPoisson.CrossoverWishartRadialDefectRows
public import NHBandPoisson.GinibreWishartNormTail
public import NHBandPoisson.GinibreWishartQuadraticMoments
public import NHBandPoisson.GinibreRingAugmentedRadialChart
public import NHBandPoisson.GinibreFrameQuadraticTransferTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial row costs on the exceptional radial sites still have
vanishing total mass at bounded aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverWishartRadiusBadSet {J : Type*} (r : ℝ) : Set (J→M) :=
  {S | ∃ i,r<‖S i-1‖}

def crossoverWishartRadiusDefectWeight (r A : ℝ) (p : ℕ) (R : M) : ℝ≥0∞ :=
  if r<‖R-1‖ then ENNReal.ofReal ((A*(1+‖R‖))^p) else 1

theorem measurable_crossoverWishartRadiusDefectWeight (r A : ℝ) (p : ℕ) :
    Measurable (crossoverWishartRadiusDefectWeight (k:=k) r A p) := by
  apply Measurable.ite (measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable))
  · exact (((continuous_const.add continuous_norm).const_mul A).pow p).measurable.ennreal_ofReal
  · exact measurable_const

set_option maxHeartbeats 2400000 in
theorem exists_crossoverWishartRadius_far_power_bound (hk : 0<k) (p : ℕ) {r : ℝ} (hr : 0<r) :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ W : ℕ, k≤W → 4*p≤W →
      (∫⁻ R : M in {R | r<‖R-1‖},ENNReal.ofReal ((1+‖R‖)^p)
        ∂ginibreScaledWishartLaw (W:ℝ) W k)≤ENNReal.ofReal (C*Real.exp (-c*W)) := by
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast hk
  have hk₁ : 1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  let e := min (1/2) (r/(4*(k:ℝ)))
  have he : 0<e := lt_min (by norm_num) (div_pos hr (by positivity))
  have he₁ : e<1 := (min_le_left _ _).trans_lt (by norm_num)
  let c := ginibreWishartTwoSidedRate e/2
  let C := (k:ℝ)^p*Real.exp (4*(k:ℝ)*(p:ℝ)/2)*Real.sqrt (4*(k:ℝ)^2)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,c,hC,half_pos (ginibreWishartTwoSidedRate_pos he he₁),?_⟩
  intro W hW hp
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let A := {R : M | r<‖R-1‖}
  let B := {R : M | 4*e≤ginibreRadialEntryNorm (R-1)}
  have hSub : A⊆B := by
    intro R hR
    have h := (show r<‖R-1‖ from hR).le.trans (l2_norm_le_ginibreRadialEntryNorm (R-1))
    have h₀ : e≤r/(4*(k:ℝ)) := min_le_right _ _
    change 4*e≤ginibreRadialEntryNorm (R-1)
    have h₁ : e*(4*(k:ℝ))≤r := (le_div_iff₀ (by positivity)).mp h₀
    exact (mul_le_mul_iff_of_pos_left hk₀).mp (by nlinarith only [h,h₁])
  have hPoint (R : M) : (1+‖R‖)^p≤(k:ℝ)^p*(1+ginibreRadialEntryNorm R)^p := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) _ p
    calc
      _ ≤ (k:ℝ)+(k:ℝ)*ginibreRadialEntryNorm R :=
        add_le_add hk₁ (l2_norm_le_ginibreRadialEntryNorm R)
      _ = _ := by ring
  have hFar := lintegral_ginibreWishart_matrix_far_pow_le W hk hW p hp he he₁
  change (∫⁻ R in B,ENNReal.ofReal ((1+ginibreRadialEntryNorm R)^p) ∂μ)≤_ at hFar
  change (∫⁻ R in A,ENNReal.ofReal ((1+‖R‖)^p) ∂μ)≤_
  refine (lintegral_mono_set hSub).trans ?_
  refine (lintegral_mono (fun R ↦ (ENNReal.ofReal_le_ofReal (hPoint R)).trans_eq
    (ENNReal.ofReal_mul (pow_nonneg hk₀.le _)))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hFar).trans_eq ?_
  rw [ginibreOfReal_exp_rpow_half,ENNReal.ofReal_mul (by positivity : 0≤4*(k:ℝ)^2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ginibreOfReal_exp_rpow_half,
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0≤4*(k:ℝ)^2) (by norm_num),
    ← Real.sqrt_eq_rpow]
  dsimp only [C,c]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg hk₀.le _)]
  have hExp : -ginibreWishartTwoSidedRate e*(W:ℝ)/2=-(ginibreWishartTwoSidedRate e/2)*(W:ℝ) := by ring
  rw [hExp]
  congr 1
  ring


theorem tendsto_setLIntegral_crossoverWishartRadiusDefectWeight_zero
    (hk : 0<k) (p : ℕ) {r B D : ℝ} (hr : 0<r) (hB : 0≤B) (hD : 0≤D)
    (W : ℕ→ℕ) (hW : Tendsto W atTop atTop) (J : ℕ→Type*) [∀ n,Fintype (J n)]
    (hRatio : ∀ᶠ n in atTop,(Fintype.card (J n):ℝ)≤D*(W n:ℝ)) :
    Tendsto (fun n ↦ ∫⁻ S : J n→M in {S | ∃ i,r<‖S i-1‖},
      ∏ i,crossoverWishartRadiusDefectWeight r (B*(1+Fintype.card (J n))^2) p (S i)
        ∂Measure.pi (fun _ : J n ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) k)) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,H⟩ := exists_crossoverWishartRadius_far_power_bound hk p hr
  let μ n := ginibreScaledWishartLaw (W n:ℝ) (W n) k
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := isProbabilityMeasure_ginibreScaledWishartLaw_self k (W n)
  let A (n : ℕ) : ℝ := B*(1+Fintype.card (J n))^2
  let E := {R : M | r<‖R-1‖}
  let ε (n : ℕ) : ℝ := (A n)^p*(C*Real.exp (-c*(W n:ℝ)))
  have hA (n : ℕ) : 0≤A n := mul_nonneg hB (sq_nonneg _)
  have hε (n : ℕ) : 0≤ε n :=
    mul_nonneg (pow_nonneg (hA n) _) (mul_nonneg hC.le (Real.exp_nonneg _))
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable)
  have hF : ∀ᶠ n in atTop,(∫⁻ R in E,crossoverWishartRadiusDefectWeight r (A n) p R ∂μ n)≤
      ENNReal.ofReal (ε n) := by
    filter_upwards [hW.eventually_ge_atTop k,hW.eventually_ge_atTop (4*p)] with n hn hp
    have he : (∫⁻ R in E,crossoverWishartRadiusDefectWeight r (A n) p R ∂μ n)=
        ∫⁻ R in E, ENNReal.ofReal ((A n)^p)*ENNReal.ofReal ((1+‖R‖)^p) ∂μ n := by
      apply setLIntegral_congr_fun hE
      intro R hR
      simp only [crossoverWishartRadiusDefectWeight,ite_eq_left (show r<‖R-1‖ from hR),
        mul_pow,ENNReal.ofReal_mul (pow_nonneg (hA n) p)]
    rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (pow_nonneg (hA n) p)]
    exact mul_le_mul' le_rfl (H (W n) hn hp)
  have hRate : Tendsto (fun n ↦ (Fintype.card (J n):ℝ)*ε n) atTop (𝓝 0) := by
    let K := D*C*(B*(1+D)^2)^p
    let b (n : ℕ) := K*((W n:ℝ)^(2*p+1)*Real.exp (-c*(W n:ℝ)))
    have hCast : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
    have hLim : Tendsto b atTop (𝓝 0) := by
      have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*p+1:ℕ):ℝ) c hc).comp
        hCast).const_mul K
      change Tendsto (fun n ↦ K*((W n:ℝ)^((2*p+1:ℕ):ℝ)*Real.exp (-c*(W n:ℝ))))
        atTop (𝓝 (K*0)) at h
      simpa only [Real.rpow_natCast,mul_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hε n)) ?_
    filter_upwards [hRatio,hW.eventually_ge_atTop 1] with n hn h₁
    have hW₁ : (1:ℝ)≤W n := by exact_mod_cast h₁
    have hL : 1+(Fintype.card (J n):ℝ)≤(1+D)*(W n:ℝ) := by
      nlinarith only [hn,hW₁]
    have hl : 0≤1+(Fintype.card (J n):ℝ) := by positivity
    have hAn : A n≤B*((1+D)*(W n:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hL _) hB
    calc
      _ ≤ (D*(W n:ℝ))*(B*((1+D)*(W n:ℝ))^2)^p*(C*Real.exp (-c*(W n:ℝ))) := by
        rw [show (Fintype.card (J n):ℝ)*ε n=(Fintype.card (J n):ℝ)*(A n)^p*
          (C*Real.exp (-c*(W n:ℝ))) by unfold ε; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hn (pow_le_pow_left₀ (hA n) hAn _)
          (pow_nonneg (hA n) _) (mul_nonneg hD (Nat.cast_nonneg _)))
          (mul_nonneg hC.le (Real.exp_nonneg _))
      _ = b n := by
        unfold b K
        rw [mul_pow ((1+D):ℝ),← mul_assoc B, mul_pow,← pow_mul,pow_succ]
        ring
  exact tendsto_setLIntegral_pi_product_rareDefect_zero J μ E hE
    (fun n ↦ crossoverWishartRadiusDefectWeight r (A n) p)
    (fun _ ↦ measurable_crossoverWishartRadiusDefectWeight _ _ _)
    (fun _ _ hx ↦ ite_eq_right hx) ε hε hF hRate


theorem prod_crossoverWishartRadiusDefectWeight_eq_pow {l m p : ℕ}
    (r A : ℝ) (hA : 0≤A) (S : Fin (l+1)→M) :
    (∏ i,crossoverWishartRadiusDefectWeight r A (p*m) (S i))=
      ENNReal.ofReal ((∏ i∈crossoverWishartRadiusDefectSites r S,
        (A*(1+‖S i‖))^m)^p) := by
  have h₀ (i : Fin (l+1)) : 0≤A*(1+‖S i‖) := by positivity
  rw [← Finset.prod_pow,ENNReal.ofReal_prod_of_nonneg]
  · rw [crossoverWishartRadiusDefectSites,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    unfold crossoverWishartRadiusDefectWeight
    by_cases h : crossoverWishartRadiusDefect r S i
    · have h' : r<‖S i-1‖ := h
      simp only [ite_eq_left h,ite_eq_left h',← pow_mul,Nat.mul_comm m p]
    · have h' : ¬r<‖S i-1‖ := h
      simp only [ite_eq_right h,ite_eq_right h']
  · intro i _
    exact pow_nonneg (pow_nonneg (h₀ i) _) _


theorem lintegral_pi_crossoverWishartRadiusDefectWeight_le {J : Type*} [Fintype J]
    (W : ℕ) (r A : ℝ) (p : ℕ) :
    (∫⁻ S : J→M,∏ i,crossoverWishartRadiusDefectWeight r A p (S i)
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤
      1+(∫⁻ S : J→M in {S | ∃ i,r<‖S i-1‖},∏ i,crossoverWishartRadiusDefectWeight r A p (S i)
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)) := by
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  let ν := Measure.pi (fun _ : J ↦ μ)
  let E := {S : J→M | ∃ i,r<‖S i-1‖}
  let f (S : J→M) := ∏ i,crossoverWishartRadiusDefectWeight r A p (S i)
  have hE : MeasurableSet E := by
    rw [show E=⋃ i : J,{S | r<‖S i-1‖} by ext S; simp [E]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const ((measurable_pi_apply i).sub_const _).norm
  have hf (S : J→M) (hS : S∈Eᶜ) : f S=1 := by
    apply Finset.prod_eq_one
    intro i _
    exact ite_eq_right (fun hi ↦ hS ⟨i,hi⟩)
  have hI : (∫⁻ S in Eᶜ,f S ∂ν)≤1 := by
    rw [setLIntegral_congr_fun hE.compl hf,lintegral_const,one_mul,Measure.restrict_apply_univ]
    exact prob_le_one
  change (∫⁻ S,f S ∂ν)≤1+∫⁻ S in E,f S ∂ν
  calc
    _ = (∫⁻ S in E,f S ∂ν)+(∫⁻ S in Eᶜ,f S ∂ν) := by
      rw [← lintegral_add_measure,Measure.restrict_add_restrict_compl hE]
    _ ≤ _ := (add_le_add le_rfl hI).trans_eq (add_comm _ _)

end NHBandPoisson
