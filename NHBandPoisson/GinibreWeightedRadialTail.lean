module

public import NHBandPoisson.GinibreRadialFailureProduct
public import NHBandPoisson.GinibreWishartPositiveChart
public import NHBandPoisson.GinibreWishartTraceMoments

/-! A growing polynomial mark can be included in exponentially rare radial failures. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [MeasurableSpace X]

theorem lintegral_pi_ginibreFailureWeight_mark_le (μ : Measure X) [IsProbabilityMeasure μ]
    {B : Set X} (hB : MeasurableSet B) (a : ℝ≥0∞) (f : (I → X) → ℝ≥0∞) (hf : Measurable f) :
    let ν := Measure.pi (fun _ : I ↦ μ)
    let B₀ := {x : I → X | ∃ i, x i∈B}
    (∫⁻ x : I → X, B₀.indicator (fun x ↦ f x*∏ i, ginibreFailureWeight B a (x i)) x ∂ν) ≤
      (∫⁻ x, (f x)^2 ∂ν)^(1/2:ℝ) *
        ((Fintype.card I:ℝ≥0∞)*(a^2*μ B*(1+a^2*μ B)^(Fintype.card I-1)))^(1/2:ℝ) := by
  intro ν B₀
  let g (x : I → X) := B₀.indicator (fun x ↦ ∏ i, ginibreFailureWeight B a (x i)) x
  have hB₀ : MeasurableSet B₀ := by
    have h : B₀ = ⋃ i : I, (fun x : I → X ↦ x i) ⁻¹' B := by ext x; simp [B₀]
    rw [h]
    exact MeasurableSet.iUnion (fun i ↦ measurable_pi_apply i hB)
  have hg : Measurable g := (Finset.measurable_prod _ (fun i _ ↦
    (measurable_ginibreFailureWeight hB a).comp (measurable_pi_apply i))).indicator hB₀
  have hfg (x : I → X) : B₀.indicator (fun x ↦ f x*∏ i, ginibreFailureWeight B a (x i)) x =
      f x*g x := by
    by_cases hx : x∈B₀ <;> simp [g,hx]
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h₂ hf.aemeasurable hg.aemeasurable
  have hgSq (x : I → X) : (g x)^2 =
      B₀.indicator (fun x ↦ ∏ i, ginibreFailureWeight B (a^2) (x i)) x := by
    by_cases hx : x∈B₀
    · simp only [g,indicator_of_mem hx]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      classical
      by_cases hi : x i∈B <;> simp [ginibreFailureWeight,Set.piecewise,hi]
    · simp [g,hx]
  have hBad := lintegral_pi_ginibreFailureWeight_union_le (I:=I) μ hB (a^2)
  have hBad' : (∫⁻ x, (g x)^2 ∂ν) ≤
      (Fintype.card I:ℝ≥0∞)*(a^2*μ B*(1+a^2*μ B)^(Fintype.card I-1)) := by
    simp only [hgSq]
    exact hBad
  simp_rw [hfg]
  have h' : (∫⁻ x, f x*g x ∂ν) ≤
      (∫⁻ x, (f x)^2 ∂ν)^(1/2:ℝ)*(∫⁻ x, (g x)^2 ∂ν)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      ENNReal.rpow_natCast] using h
  exact h'.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hBad' (by norm_num)))

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem measurable_ginibreMatrixField_norm : Measurable (fun R : I → M ↦ ‖R‖) := by
  apply measurable_of_Iio
  intro t
  change MeasurableSet {R : I → M | ‖R‖ < t}
  by_cases ht : 0 < t
  · have h : {R : I → M | ‖R‖ < t} = ⋂ i : I, {R : I → M | ‖R i‖ < t} := by
      ext R
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,pi_norm_lt_iff ht]
    rw [h]
    have hCont : Continuous (fun R : M ↦ ‖R‖) := continuous_norm
    have hNorm : Measurable (fun R : M ↦ ‖R‖) := hCont.measurable
    exact MeasurableSet.iInter (fun i ↦ measurableSet_lt (hNorm.comp (measurable_pi_apply i)) measurable_const)
  · have h : {R : I → M | ‖R‖ < t} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun R h ↦ ht ((norm_nonneg R).trans_lt h)
    rw [h]
    exact MeasurableSet.empty

def ginibreWishartRadialFailure (b : ℝ) : Set M :=
  {R | ¬(R-(b:ℂ) • (1:M)).PosSemidef}

theorem measurableSet_ginibreWishartRadialFailure (b : ℝ) :
    MeasurableSet (ginibreWishartRadialFailure (k:=k) b) := by
  exact ((Matrix.posSemidef_is_closed (n:=Fin k) (𝕜:=ℂ)).measurableSet.preimage
    (continuous_id.sub continuous_const).measurable).compl

def ginibreWishartTwoSidedRate (ε : ℝ) : ℝ :=
  min (ε-Real.log (1+ε)) (-ε-Real.log (1-ε))

theorem ginibreWishartTwoSidedRate_pos {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    0 < ginibreWishartTwoSidedRate ε :=
  lt_min (ginibreGamma_upperDeviation_rate_pos hε) (ginibreGamma_lowerDeviation_rate_pos hε hε₁)

theorem measure_ginibreWishartRadialFailure_le (W : ℕ) (hW : 0 < W)
    {b ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hb : (k:ℝ)*(4*ε) ≤ 1-b) :
    ginibreScaledWishartLaw (W:ℝ) W k (ginibreWishartRadialFailure b) ≤
      ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ))) := by
  let ν := ginibreScaledWishartLaw (W:ℝ) W k
  let _ : IsProbabilityMeasure ν := by
    have hS : Measurable (fun R : M ↦ ((W:ℝ)⁻¹:ℝ) • R) := (continuous_id.const_smul (W:ℝ)⁻¹).measurable
    exact (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw W k)
      hS.aemeasurable).mpr inferInstance
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  apply ENNReal.ofReal_le_ofReal
  have hP : ν.real (ginibreWishartRadialFailure b) ≤
      (2*(k:ℝ)^2)*(Real.exp (-((ε-Real.log (1+ε))*(W:ℝ))) +
        Real.exp (-((-ε-Real.log (1-ε))*(W:ℝ)))) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hW.ne'
    exact_mod_cast measureReal_ginibreWishart_below_cone w hε hε₁ hb
  refine hP.trans ?_
  let c := ginibreWishartTwoSidedRate ε
  have hW' : 0 ≤ (W:ℝ) := by positivity
  have h₁ : Real.exp (-((ε-Real.log (1+ε))*(W:ℝ))) ≤ Real.exp (-c*(W:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left (ε-Real.log (1+ε)) (-ε-Real.log (1-ε))) hW'
    change c*(W:ℝ) ≤ _ at h
    linarith only [h]
  have h₂ : Real.exp (-((-ε-Real.log (1-ε))*(W:ℝ))) ≤ Real.exp (-c*(W:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right (ε-Real.log (1+ε)) (-ε-Real.log (1-ε))) hW'
    change c*(W:ℝ) ≤ _ at h
    linarith only [h]
  calc
    _ ≤ (2*(k:ℝ)^2)*(Real.exp (-c*(W:ℝ))+Real.exp (-c*(W:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by unfold c; ring

/-- Including a polynomial mark and an exponential penalty still gives exponential radial decay. -/
theorem lintegral_ginibreWishart_weightedFailure_mark_le [Nonempty I]
    (W : ℕ) (hk : 0 < k) (hkw : k ≤ W) (p : ℕ) (hp : 4*p ≤ W)
    {ε γ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) {B : Set M} (hB : MeasurableSet B)
    (hMass : ginibreScaledWishartLaw (W:ℝ) W k B ≤
      ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ))))
    (hγ : 2*γ ≤ ginibreWishartTwoSidedRate ε*(W:ℝ)/2) :
    let ν := ginibreScaledWishartLaw (W:ℝ) W k
    let C := 4*(k:ℝ)^2
    let rate := ginibreWishartTwoSidedRate ε
    (∫⁻ R : I → M, {R : I → M | ∃ i, R i∈B}.indicator
        (fun R ↦ ENNReal.ofReal ((1+‖R‖)^p) *
          ∏ i, ginibreFailureWeight B (ENNReal.ofReal (Real.exp γ)) (R i)) R
      ∂Measure.pi (fun _ : I ↦ ν)) ≤
      ((Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ))))^(1/2:ℝ) *
      ((Fintype.card I:ℝ≥0∞)*(ENNReal.ofReal (C*Real.exp (-rate*(W:ℝ)/2)) *
        (1+ENNReal.ofReal C)^(Fintype.card I-1)))^(1/2:ℝ) := by
  intro ν C rate
  let a := ENNReal.ofReal (Real.exp γ)
  let _ : IsProbabilityMeasure ν := by
    have hS : Measurable (fun R : M ↦ ((W:ℝ)⁻¹:ℝ) • R) := (continuous_id.const_smul (W:ℝ)⁻¹).measurable
    exact (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw W k)
      hS.aemeasurable).mpr inferInstance
  let f (R : I → M) := ENNReal.ofReal ((1+‖R‖)^p)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_const.add measurable_ginibreMatrixField_norm).pow_const p)
  refine (lintegral_pi_ginibreFailureWeight_mark_le ν hB a f hf).trans ?_
  have hM : (∫⁻ R : I → M, (f R)^2 ∂Measure.pi (fun _ : I ↦ ν)) ≤
      (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ))) := by
    have h := lintegral_ginibreWishart_field_one_add_maxNorm_pow_le (r:=W) (I:=I) hk hkw (2*p) (by omega)
    have hEq (R : I → M) : (f R)^2 = ENNReal.ofReal ((1+‖R‖)^(2*p)) := by
      unfold f
      rw [← ENNReal.ofReal_pow (by positivity),← pow_mul,Nat.mul_comm p]
    simp_rw [hEq]
    have hx : 2*(k:ℝ)*((2*p:ℕ):ℝ) = 4*(k:ℝ)*(p:ℝ) := by push_cast; ring
    rwa [hx] at h
  have hP : a^2*ν B ≤ ENNReal.ofReal (C*Real.exp (-rate*(W:ℝ)/2)) := by
    have h := hMass
    change ν B ≤ ENNReal.ofReal (C*Real.exp (-rate*(W:ℝ))) at h
    refine (mul_le_mul' le_rfl h).trans ?_
    unfold a
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp [C]; positivity)
    push_cast
    change 2*γ ≤ rate*(W:ℝ)/2 at hγ
    linarith only [hγ]
  have hP' : a^2*ν B ≤ ENNReal.ofReal C := by
    refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
    have hRate : 0 ≤ rate := (ginibreWishartTwoSidedRate_pos hε hε₁).le
    have hE : Real.exp (-rate*(W:ℝ)/2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate) (by positivity)) (by norm_num))
    exact mul_le_of_le_one_right (by dsimp [C]; positivity) hE
  apply mul_le_mul'
  · exact ENNReal.rpow_le_rpow hM (by norm_num)
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    gcongr

/-- Including a polynomial mark and an exponential penalty still gives exponential radial decay. -/
theorem lintegral_ginibreWishartRadialFailure_mark_le [Nonempty I]
    (W : ℕ) (hk : 0 < k) (hkw : k ≤ W) (p : ℕ) (hp : 4*p ≤ W)
    {b ε γ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hb : (k:ℝ)*(4*ε) ≤ 1-b)
    (hγ : 2*γ ≤ ginibreWishartTwoSidedRate ε*(W:ℝ)/2) :
    let ν := ginibreScaledWishartLaw (W:ℝ) W k
    let B := ginibreWishartRadialFailure (k:=k) b
    let C := 4*(k:ℝ)^2
    let rate := ginibreWishartTwoSidedRate ε
    (∫⁻ R : I → M, {R : I → M | ∃ i, R i∈B}.indicator
        (fun R ↦ ENNReal.ofReal ((1+‖R‖)^p) *
          ∏ i, ginibreFailureWeight B (ENNReal.ofReal (Real.exp γ)) (R i)) R
      ∂Measure.pi (fun _ : I ↦ ν)) ≤
      ((Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ))))^(1/2:ℝ) *
      ((Fintype.card I:ℝ≥0∞)*(ENNReal.ofReal (C*Real.exp (-rate*(W:ℝ)/2)) *
        (1+ENNReal.ofReal C)^(Fintype.card I-1)))^(1/2:ℝ) := by
  apply lintegral_ginibreWishart_weightedFailure_mark_le W hk hkw p hp hε hε₁
    (measurableSet_ginibreWishartRadialFailure b) ?_ hγ
  exact measure_ginibreWishartRadialFailure_le W (hk.trans_le hkw) hε hε₁ hb

end NHBandPoisson
