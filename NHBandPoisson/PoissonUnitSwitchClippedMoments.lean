module

public import NHBandPoisson.PoissonUnitSwitchThresholdMixing
public import Mathlib.Probability.Moments.Variance

/-! Clipping the unit counts gives bounded moments. Their covariance
is a finite sum of covariances of threshold indicators. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def clippedPoissonUnitSwitchCount (M : ℕ) (a : ℝ) (p : State) : ℝ :=
  (min M (poissonUnitSwitchCount a p) : ℕ)

def clippedPoissonUnitSwitchMean (M : ℕ) : ℝ :=
  ∫ p, clippedPoissonUnitSwitchCount M 0 p ∂law

theorem measurable_clippedPoissonUnitSwitchCount (M : ℕ) (a : ℝ) :
    Measurable (clippedPoissonUnitSwitchCount M a) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ ↦ ((min M n : ℕ) : ℝ))).comp (measurable_poissonUnitSwitchCount a)

theorem memLp_clippedPoissonUnitSwitchCount (M : ℕ) (a : ℝ) :
    MemLp (clippedPoissonUnitSwitchCount M a) 2 law := by
  apply MemLp.of_bound (measurable_clippedPoissonUnitSwitchCount M a).aestronglyMeasurable M
  exact ae_of_all _ fun p ↦ by
    rw [clippedPoissonUnitSwitchCount,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_left M (poissonUnitSwitchCount a p)

theorem integral_clippedPoissonUnitSwitchCount (M : ℕ) (a : ℝ) :
    (∫ p, clippedPoissonUnitSwitchCount M a p ∂law) = clippedPoissonUnitSwitchMean M := by
  let F (n : ℕ) : ℝ := (min M n : ℕ)
  have hF : Measurable F := Measurable.of_discrete
  change (∫ p, F (poissonUnitSwitchCount a p) ∂law) = ∫ p, F (poissonUnitSwitchCount 0 p) ∂law
  rw [← integral_map (measurable_poissonUnitSwitchCount a).aemeasurable hF.aestronglyMeasurable,
    ← integral_map (measurable_poissonUnitSwitchCount 0).aemeasurable hF.aestronglyMeasurable,
    map_law_poissonUnitSwitchCount a,map_law_poissonUnitSwitchCount 0]

theorem tendsto_clippedPoissonUnitSwitchMean :
    Tendsto clippedPoissonUnitSwitchMean atTop (𝓝 (4/Real.pi)) := by
  rw [← integral_poissonUnitSwitchCount 0]
  have hInt : Integrable (fun p ↦ (poissonUnitSwitchCount 0 p : ℝ)) law := by
    apply Integrable.of_integral_ne_zero
    rw [integral_poissonUnitSwitchCount]
    positivity
  apply tendsto_integral_of_dominated_convergence (fun p ↦ (poissonUnitSwitchCount 0 p : ℝ))
    (fun M ↦ (measurable_clippedPoissonUnitSwitchCount M 0).aestronglyMeasurable) hInt
  · intro M
    apply ae_of_all
    intro p
    rw [clippedPoissonUnitSwitchCount,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_right M (poissonUnitSwitchCount 0 p)
  · apply ae_of_all
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (poissonUnitSwitchCount 0 p)] with M hM
    rw [clippedPoissonUnitSwitchCount,min_eq_right hM]

def unitSwitchThresholdIndicator (a : ℝ) (k : ℕ) : State → ℝ :=
  {p | k < poissonUnitSwitchCount a p}.indicator (fun _ ↦ 1)

theorem measurableSet_unitSwitchThreshold (a : ℝ) (k : ℕ) :
    MeasurableSet {p | k < poissonUnitSwitchCount a p} :=
  measurableSet_lt measurable_const (measurable_poissonUnitSwitchCount a)

theorem memLp_unitSwitchThresholdIndicator (a : ℝ) (k : ℕ) :
    MemLp (unitSwitchThresholdIndicator a k) 2 law := by
  have hm : Measurable (unitSwitchThresholdIndicator a k) :=
    measurable_const.indicator (measurableSet_unitSwitchThreshold a k)
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  apply ae_of_all
  intro p
  by_cases h : k < poissonUnitSwitchCount a p <;> simp [unitSwitchThresholdIndicator,h]

theorem clippedPoissonUnitSwitchCount_eq_sum_indicators (M : ℕ) (a : ℝ) (p : State) :
    clippedPoissonUnitSwitchCount M a p = ∑ k ∈ Finset.range M, unitSwitchThresholdIndicator a k p := by
  classical
  have h : (Finset.range M).filter (fun k ↦ k < poissonUnitSwitchCount a p) =
      Finset.range (min M (poissonUnitSwitchCount a p)) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  change ((min M (poissonUnitSwitchCount a p) : ℕ) : ℝ) = _
  simp_rw [unitSwitchThresholdIndicator,indicator_apply,mem_ofPred_eq,← Finset.sum_filter]
  rw [h]
  simp

theorem covariance_unitSwitchThresholdIndicator_eq (a b : ℝ) (k l : ℕ) :
    let A := {p | k < poissonUnitSwitchCount a p}
    let B := {p | l < poissonUnitSwitchCount b p}
    cov[unitSwitchThresholdIndicator a k,unitSwitchThresholdIndicator b l;law] =
      law.real (A ∩ B)-law.real A*law.real B := by
  intro A B
  have hMul : unitSwitchThresholdIndicator a k * unitSwitchThresholdIndicator b l =
      (A ∩ B).indicator (fun _ ↦ (1:ℝ)) := by
    funext p
    change A.indicator (fun _ ↦ (1:ℝ)) p * B.indicator (fun _ ↦ (1:ℝ)) p = _
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [ha,hb]
  rw [covariance_eq_sub (memLp_unitSwitchThresholdIndicator a k) (memLp_unitSwitchThresholdIndicator b l),hMul]
  change (∫ p, (A ∩ B).indicator (fun _ ↦ (1:ℝ)) p ∂law)
      -(∫ p, A.indicator (fun _ ↦ (1:ℝ)) p ∂law)*(∫ p, B.indicator (fun _ ↦ (1:ℝ)) p ∂law) = _
  have hA : MeasurableSet A := measurableSet_unitSwitchThreshold a k
  have hB : MeasurableSet B := measurableSet_unitSwitchThreshold b l
  change (∫ p, (A ∩ B).indicator (1 : State → ℝ) p ∂law)
      -(∫ p, A.indicator (1 : State → ℝ) p ∂law)*(∫ p, B.indicator (1 : State → ℝ) p ∂law) = _
  rw [integral_indicator_one (hA.inter hB),integral_indicator_one hA,integral_indicator_one hB]

theorem abs_covariance_unitSwitchThresholdIndicator_le (a b : ℝ) (k l : ℕ) :
    |cov[unitSwitchThresholdIndicator a k,unitSwitchThresholdIndicator b l;law]| ≤
      4*Real.exp (Real.pi/2)*Real.exp (-(Real.pi*dist a b/16)) := by
  rw [covariance_unitSwitchThresholdIndicator_eq]
  by_cases h : 8 ≤ dist a b
  · refine (abs_real_unitSwitchThreshold_inter_sub_prod_le h k l).trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hSq : dist a b ≤ dist a b ^ 2 := by nlinarith [sq_nonneg (dist a b-1)]
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hSq Real.pi_pos.le]
  · let A := {p | k < poissonUnitSwitchCount a p}
    let B := {p | l < poissonUnitSwitchCount b p}
    have hOne : |law.real (A ∩ B)-law.real A * law.real B| ≤ 1 := by
      have hA : law.real A ≤ 1 := measureReal_le_one
      have hB : law.real B ≤ 1 := measureReal_le_one
      have hNonnegA : 0 ≤ law.real A := measureReal_nonneg
      have hNonnegB : 0 ≤ law.real B := measureReal_nonneg
      have hPr : law.real A * law.real B ≤ 1 := by
        simpa only [one_mul] using mul_le_mul hA hB hNonnegB (by norm_num : (0:ℝ) ≤ 1)
      have hAB₀ : 0 ≤ law.real (A ∩ B) := measureReal_nonneg
      have hAB₁ : law.real (A ∩ B) ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg hNonnegA hNonnegB]⟩
    refine hOne.trans ?_
    rw [mul_assoc,← Real.exp_add]
    have he : 0 ≤ Real.pi/2 + -(Real.pi*dist a b/16) := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) Real.pi_pos.le]
    have hExp := Real.one_le_exp_iff.mpr he
    linarith

theorem abs_covariance_clippedPoissonUnitSwitchCount_le (M : ℕ) (a b : ℝ) :
    |cov[clippedPoissonUnitSwitchCount M a,clippedPoissonUnitSwitchCount M b;law]| ≤
      (M:ℝ)^2*(4*Real.exp (Real.pi/2)*Real.exp (-(Real.pi*dist a b/16))) := by
  have ha := funext (clippedPoissonUnitSwitchCount_eq_sum_indicators M a)
  have hb := funext (clippedPoissonUnitSwitchCount_eq_sum_indicators M b)
  rw [ha,hb,covariance_fun_sum_fun_sum' (fun i _ ↦ memLp_unitSwitchThresholdIndicator a i)
    (fun j _ ↦ memLp_unitSwitchThresholdIndicator b j)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ abs_covariance_unitSwitchThresholdIndicator_le a b i j)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end NHBandPoisson.PlanarPoissonSample
