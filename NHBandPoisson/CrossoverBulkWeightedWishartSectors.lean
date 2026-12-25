module

public import NHBandPoisson.CrossoverBulkDamagedRadialTail
public import NHBandPoisson.CrossoverRadialInterpolationError
public import NHBandPoisson.CrossoverWishartClippedRadialMoments

/-! Fixed polynomial radial marks and the common trace/energy weight
preserve exponential suppression for each Wishart radius outside its chart. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverBulkWishartTailMark (n p : ℕ) (r c : ℝ) (A : M) : ℝ≥0∞ :=
  ({A : M | r<‖A-1‖} : Set M).indicator
    (fun A ↦ crossoverBulkDamagedRadialPenalty n r c A*ENNReal.ofReal ((1+‖A‖)^p)) A

theorem measurable_crossoverBulkWishartTailMark (n p : ℕ) (r c : ℝ) :
    Measurable (crossoverBulkWishartTailMark (k:=k) n p r c) :=
  ((measurable_crossoverBulkDamagedRadialPenalty n r c).mul
    (((continuous_const.add continuous_norm).pow p).measurable.ennreal_ofReal)).indicator
    (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable)

theorem crossoverBulkWishartTailMark_sq (n p : ℕ) (r c : ℝ) (A : M) :
    crossoverBulkWishartTailMark n p r c A^2=crossoverBulkWishartTailMark n (p*2) r (2*c) A := by
  by_cases h : r<‖A-1‖
  · simp only [crossoverBulkWishartTailMark,indicator_of_mem (show A∈{A : M | r<‖A-1‖} from h),
      crossoverBulkDamagedRadialPenalty,ite_eq_left h,mul_pow,
      ← ENNReal.ofReal_pow (show 0≤(1+‖A‖)^p by positivity),← ENNReal.ofReal_pow (Real.exp_nonneg _),
      ← Real.exp_nat_mul,← pow_mul]
    congr 3
    push_cast
    ring
  · simp only [crossoverBulkWishartTailMark,indicator_of_notMem (show A∉{A : M | r<‖A-1‖} from h),
      Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0)]

set_option maxHeartbeats 5300000 in
theorem exists_lintegral_crossoverBulkWishartWeightedSector_le
    (hk : 0<k) (p : ℕ) {r A B H : ℝ} (hr : 0<r) (hA : 0≤A) (hB : 0≤B) :
    ∃ W₀ : ℕ, ∃ C K b : ℝ,0<C ∧ 0<K ∧ 0<b ∧
      ∀ {l n W : ℕ},W₀≤W → n≤W → (l+1:ℝ)/W≤H →
      ∀ (c : ℝ),0≤c → c*(8*(k:ℝ)^2)≤b → ∀ D : Finset (Fin (l+1)),
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W k)
      (∫⁻ S : Fin (l+1)→M,
        ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)|+
          B*ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip r S))) *
        ∏ i∈D,crossoverBulkWishartTailMark n p r c (S i) ∂μ) ≤
      ENNReal.ofReal C*(ENNReal.ofReal (K*Real.exp (-b*W)))^D.card := by
  obtain ⟨W₁,C₁,hC₁,HC⟩ := exists_lintegral_ginibreWishart_clipped_radial_envelope_le hk
    (D:=H) hr (show 0≤2*A by positivity) (show 0≤2*B by positivity)
  obtain ⟨K,β,hK,hβ,HK⟩ := exists_lintegral_crossoverBulkDamagedRadialPenalty_far_le hk (p*2) hr
  let b := β/2
  let C := max 1 (C₁^(1/2:ℝ)).toReal
  have hC : 0<C := zero_lt_one.trans_le (le_max_left _ _)
  have hC' : C₁^(1/2:ℝ)≤ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₁)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨max W₁ (max k (4*(p*2))),C,Real.sqrt K,b,hC,Real.sqrt_pos.mpr hK,half_pos hβ,?_⟩
  intro l n W hW hn hAspect c hc hcb D μ
  have hK₀ : k≤W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW
  have hp : 4*(p*2)≤W := ((le_max_right _ _).trans (le_max_right _ _)).trans hW
  let ν := ginibreScaledWishartLaw (W:ℝ) W k
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  let F (S : Fin (l+1)→M) := ENNReal.ofReal (Real.exp
    (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)|+
      B*ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip r S)))
  let G (S : Fin (l+1)→M) := ∏ i∈D,crossoverBulkWishartTailMark n p r c (S i)
  have hTrace : Measurable (fun S : Fin (l+1)→M ↦
      |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)|) :=
    continuous_abs.measurable.comp (measurable_ginibreWishartFieldCenteredTrace.comp
      (measurable_crossoverWishartRadiusClip r))
  have hF : Measurable F := (((hTrace.const_mul A).add
    ((measurable_ginibreWishartFieldClippedOperatorEnergy.comp
      (measurable_crossoverWishartRadiusClip r)).const_mul B)).exp).ennreal_ofReal
  have hG : Measurable G := Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_crossoverBulkWishartTailMark n p r c).comp (measurable_pi_apply i)
  have hF₂ : (∫⁻ S,F S^2 ∂μ)≤C₁ := by
    have h (S : Fin (l+1)→M) : F S^2= ENNReal.ofReal (Real.exp
      ((2*A)*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)|+
      (2*B)*ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip r S))) := by
      unfold F
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      push_cast
      congr 2
      ring
    simp_rw [h]
    exact HC ((le_max_left _ _).trans hW) hAspect
  have hTail : (∫⁻ R : M,crossoverBulkWishartTailMark n p r c R^2 ∂ν) ≤
      ENNReal.ofReal (K*Real.exp (-β*W)) := by
    simp_rw [crossoverBulkWishartTailMark_sq]
    unfold crossoverBulkWishartTailMark
    have hSet : MeasurableSet {R : M | r<‖R-1‖} :=
      measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
    rw [lintegral_indicator hSet]
    apply HK n W hK₀ hn hp (2*c) (by positivity)
    unfold b at hcb
    nlinarith only [hcb]
  have hG₂ : (∫⁻ S,G S^2 ∂μ)≤ENNReal.ofReal (K*Real.exp (-β*W))^D.card := by
    let f (i : Fin (l+1)) (R : M) := if i∈D then crossoverBulkWishartTailMark n p r c R^2 else 1
    have hf (i) : Measurable (f i) := by
      by_cases hi : i∈D
      · simpa only [f,ite_eq_left hi] using (measurable_crossoverBulkWishartTailMark (k:=k) n p r c).pow_const 2
      · simp only [f,ite_eq_right hi,measurable_const]
    have hPoint (S : Fin (l+1)→M) : G S^2=∏ i,f i (S i) := by
      rw [show G S^2=(∏ i∈D,crossoverBulkWishartTailMark n p r c (S i))^2 from rfl,← Finset.prod_pow]
      rw [show D=Finset.univ.filter (·∈D) by ext i; simp,Finset.prod_filter]
    simp_rw [hPoint]
    let g (i : Fin (l+1)) (S : Fin (l+1)→M) := f i (S i)
    have hgi : iIndepFun g μ := iIndepFun_pi (fun i ↦ (hf i).aemeasurable)
    have hgm (i : Fin (l+1)) : Measurable (g i) := (hf i).comp (measurable_pi_apply i)
    change (∫⁻ S,∏ i,g i S ∂μ) ≤ _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ g hgi hgm]
    have h (i : Fin (l+1)) : (∫⁻ S,g i S ∂μ) ≤
        (if i∈D then ENNReal.ofReal (K*Real.exp (-β*W)) else 1) := by
      have hEval := (measurePreserving_eval (μ:=fun _ : Fin (l+1) ↦ ν) i).lintegral_comp (hf i)
      change (∫⁻ S,g i S ∂μ) = _ at hEval
      rw [hEval]
      by_cases hi : i∈D
      · simpa only [f,ite_eq_left hi] using hTail
      · simp [f,hi]
    refine (Finset.prod_le_prod (fun i _ ↦ h i)).trans_eq ?_
    rw [← Finset.prod_filter,show Finset.univ.filter (·∈D)=D by ext i; simp,Finset.prod_const]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hF.aemeasurable hG.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two] at h
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hF₂ (by norm_num))
    (ENNReal.rpow_le_rpow hG₂ (by norm_num))).trans ?_)
  apply mul_le_mul' hC'
  let q := ENNReal.ofReal (K*Real.exp (-β*W))
  change (q^D.card)^(1/2:ℝ) ≤ (ENNReal.ofReal (Real.sqrt K*Real.exp (-b*W)))^D.card
  rw [← ENNReal.rpow_natCast q,← ENNReal.rpow_mul,mul_comm (D.card:ℝ),ENNReal.rpow_mul_natCast]
  refine pow_le_pow_left' ?_ _
  unfold q
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),Real.mul_rpow hK.le (Real.exp_nonneg _),
    ← Real.sqrt_eq_rpow,← Real.exp_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [show (-β*(W:ℝ))*(1/2)=-b*W by unfold b; ring]

end NHBandPoisson
