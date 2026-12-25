module

public import NHBandPoisson.PoissonUnitSwitchClippedVariance
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries

/-! Along fourth powers, both the clipping error and the deviations
of the clipped averages have summable probabilities. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

namespace NHBandPoisson

theorem ae_eventually_notMem_of_summable_measureReal_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} {f : ℕ → ℝ} (hf : Summable f)
    (h : ∀ᶠ k in atTop, μ.real (E k) ≤ f k) :
    ∀ᵐ p ∂μ, ∀ᶠ k in atTop, p ∉ E k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  have hTail : Summable (fun k : ℕ ↦ f (k+K)) := (summable_nat_add_iff K).mpr hf
  have hSum : (∑' k, μ (E (k+K))) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum fun k ↦ ?_).trans_lt hTail.tsum_ofReal_lt_top
    have hk := ENNReal.ofReal_le_ofReal (hK (k+K) (Nat.le_add_left K k))
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hk
  filter_upwards [ae_eventually_notMem (μ := μ) (s := fun k ↦ E (k+K)) hSum] with p hp
  obtain ⟨T,hT⟩ := eventually_atTop.mp hp
  refine eventually_atTop.mpr ⟨T+K,fun n hn ↦ ?_⟩
  have he := hT (n-K) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at he

namespace PlanarPoissonSample

theorem ae_eventually_unitSwitchCount_le_on_fourth_power_ranges :
    ∀ᵐ p ∂law, ∀ᶠ k : ℕ in atTop,
      ∀ j ∈ Finset.range ((k+1)^4), poissonUnitSwitchCount (j:ℝ) p ≤ k+1 := by
  let E (k : ℕ) := ⋃ j ∈ Finset.range ((k+1)^4), {p | k+1 < poissonUnitSwitchCount (j:ℝ) p}
  let f (k : ℕ) := ((k+1:ℕ):ℝ)^4*(Real.exp (-((k+1:ℕ):ℝ)/16)+Real.exp (-((k+1:ℕ):ℝ)/2))
  have hf : Summable f := by
    let F (j : ℕ) := (j:ℝ)^4*(Real.exp (-(j:ℝ)/16)+Real.exp (-(j:ℝ)/2))
    have h₁ : Summable (fun j : ℕ ↦ (j:ℝ)^4*Real.exp (-(j:ℝ)/16)) := by
      have he (j : ℕ) : -(j:ℝ)/16 = (-(1/16:ℝ))*j := by ring
      simp_rw [he]
      exact Real.summable_pow_mul_exp_neg_nat_mul 4 (by norm_num)
    have h₂ : Summable (fun j : ℕ ↦ (j:ℝ)^4*Real.exp (-(j:ℝ)/2)) := by
      have he (j : ℕ) : -(j:ℝ)/2 = (-(1/2:ℝ))*j := by ring
      simp_rw [he]
      exact Real.summable_pow_mul_exp_neg_nat_mul 4 (by norm_num)
    have hF : Summable F := by simpa only [F,mul_add] using h₁.add h₂
    exact (summable_nat_add_iff 1).mpr hF
  have hBound : ∀ᶠ k in atTop, law.real (E k) ≤ f k := by
    filter_upwards [eventually_ge_atTop (⌈64*Real.pi⌉₊)] with k hk
    have hK : 64*Real.pi ≤ ((k+1:ℕ):ℝ)+1 := by
      have h := Nat.le_ceil (64*Real.pi)
      have hk' : (⌈64*Real.pi⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_add,Nat.cast_one]
      linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
    apply (measureReal_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range ((k+1)^4), (Real.exp (-((k+1:ℕ):ℝ)/16)+Real.exp (-((k+1:ℕ):ℝ)/2)) := by
        apply Finset.sum_le_sum
        intro j _
        refine (real_poissonUnitSwitchCount_ge_le_exponential (j:ℝ) (k+1) hK).trans ?_
        rw [Nat.cast_add,Nat.cast_one]
        exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
      _ = f k := by
        simp only [f,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow]
  filter_upwards [ae_eventually_notMem_of_summable_measureReal_bound law hf hBound] with p hp
  filter_upwards [hp] with k hk
  intro j hj
  exact le_of_not_gt fun hn ↦ hk (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hn⟩⟩)

theorem real_clippedPoissonSwitchMean_deviation_le {C : ℝ} (_hC : 0 ≤ C)
    (hV : ∀ M n : ℕ, Var[clippedPoissonSwitchSum M n;law] ≤ C*(n:ℝ)*(M:ℝ)^2)
    (M : ℕ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    law.real {p | ε ≤ |clippedPoissonSwitchSum M n p/(n:ℝ)-clippedPoissonUnitSwitchMean M|} ≤
      C*(M:ℝ)^2/((n:ℝ)*ε^2) := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hCheb := meas_ge_le_variance_div_sq (c := (n:ℝ)*ε)
    (memLp_clippedPoissonSwitchSum M n) (mul_pos hN hε)
  rw [integral_clippedPoissonSwitchSum] at hCheb
  have he (p : State) : (n:ℝ)*(clippedPoissonSwitchSum M n p/(n:ℝ)-clippedPoissonUnitSwitchMean M) =
      clippedPoissonSwitchSum M n p-(n:ℝ)*clippedPoissonUnitSwitchMean M := by
    field_simp [hN.ne']
  have hSub : {p | ε ≤ |clippedPoissonSwitchSum M n p/(n:ℝ)-clippedPoissonUnitSwitchMean M|} ⊆
      {p | (n:ℝ)*ε ≤ |clippedPoissonSwitchSum M n p-(n:ℝ)*clippedPoissonUnitSwitchMean M|} := by
    intro p hp
    change (n:ℝ)*ε ≤ _
    rw [← he,abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left hp hN.le
  have hP := (measure_mono (μ := law) hSub).trans hCheb
  refine (ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hP).trans ?_
  calc
    _ ≤ (C*(n:ℝ)*(M:ℝ)^2)/((n:ℝ)*ε)^2 := div_le_div_of_nonneg_right (hV M n) (sq_nonneg _)
    _ = _ := by field_simp [hN.ne',hε.ne']

theorem ae_eventually_clippedPoissonSwitchFourthPowerMean_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂law, ∀ᶠ k : ℕ in atTop,
      |clippedPoissonSwitchSum (k+1) ((k+1)^4) p/(((k+1)^4:ℕ):ℝ)-clippedPoissonUnitSwitchMean (k+1)| < ε := by
  obtain ⟨C,hC,hV⟩ := exists_variance_clippedPoissonSwitchSum_le
  let f (k : ℕ) := (C/ε^2)*(1/((k+1:ℕ):ℝ)^2)
  have hBase : Summable (fun k : ℕ ↦ 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hF : Summable f := ((summable_nat_add_iff 1).mpr hBase).mul_left _
  have hB (k : ℕ) :
      law.real {p | ε ≤ |clippedPoissonSwitchSum (k+1) ((k+1)^4) p/(((k+1)^4:ℕ):ℝ)-
        clippedPoissonUnitSwitchMean (k+1)|} ≤ f k := by
    refine (real_clippedPoissonSwitchMean_deviation_le hC hV (k+1) (by positivity) hε).trans_eq ?_
    have hk : 0 < ((k+1:ℕ):ℝ) := by positivity
    simp only [f,Nat.cast_pow]
    field_simp [hk.ne',hε.ne']
  filter_upwards [ae_eventually_notMem_of_summable_measureReal_bound law hF (Eventually.of_forall hB)] with p hp
  exact hp.mono fun _ hk ↦ lt_of_not_ge hk

end PlanarPoissonSample

end NHBandPoisson
