module

public import NHBandPoisson.IndependentSampleMinimumSurvival
public import NHBandPoisson.ReciprocalMinimumGumbelCorrection
public import NHBandPoisson.ScaledUniformErrorDiagonal

/-! With a slow replicate schedule, the finite minimum survival
probability retains the Gumbel limit and its first correction. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem measureReal_Iic_mem_unitInterval (P : ProbabilityMeasure ℝ) (x : ℝ) :
    (P : Measure ℝ).real (Iic x) ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ (Iic x))).trans_eq probReal_univ⟩

set_option maxHeartbeats 5200000 in
theorem exists_diagonal_independentSampleMinimumSurvivalLimit
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ}
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-(Q : Measure ℝ).real (Iic x)| < ε)
    {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(Q : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(Q : Measure ℝ).real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ)) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ t : ℝ, ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let θ := reciprocalMinimumThreshold β C t (N n)
        let r := t+Real.log (C*(N n:ℝ))
        let a := Real.exp (-t)
        let G := Real.exp (-a)
        let V := independentSampleMinimumSurvival (P n i) (N n) θ
        |V-G| < ε ∧ |r*(V-G)-(-(β*a/C*κ)*G)| < ε := by
  obtain ⟨N,hMono,hN,hApp⟩ := exists_monotone_atTop_diagonal_all_scaled_uniform_errors hS hModel
  refine ⟨N,hMono,hN,?_⟩
  intro t k ε hε
  let θ := reciprocalMinimumThreshold β C t
  let r (W : ℕ) := t+Real.log (C*(W:ℝ))
  let a := Real.exp (-t)
  let G := Real.exp (-a)
  let K := -(β*a/C*κ)*G
  let q (W : ℕ) := (Q : Measure ℝ).real (Iic (θ W))
  have hq : ∀ᶠ W : ℕ in atTop, q W ∈ Icc (0:ℝ) 1 :=
    Eventually.of_forall fun W ↦ measureReal_Iic_mem_unitInterval Q (θ W)
  have hA := tendsto_mul_measureReal_Iic_reciprocalMinimumThreshold hβ hC hTail t
  have hB := tendsto_scaled_mul_measureReal_Iic_reciprocalMinimumThreshold hβ hC hSlope t
  have hR := tendsto_reciprocalMinimumLogScale_atTop hC t
  have hRatio := tendsto_reciprocalMinimumLogScale_div_atTop hC t
  have hLim : Tendsto (fun W : ℕ ↦ (1-q W)^W) atTop (𝓝 G) :=
    tendsto_survival_pow_of_tendsto_mul (Real.exp_pos _).le hq hA
  have hCorr : Tendsto (fun W : ℕ ↦ r W*((1-q W)^W-G)) atTop (𝓝 K) :=
    tendsto_scaled_survival_pow_sub_limit hq (hR.eventually_ge_atTop 0) hRatio hA hB
  have hLimEv := Metric.tendsto_nhds.mp (hLim.comp hN) (ε/2) (half_pos hε)
  have hCorrEv := Metric.tendsto_nhds.mp (hCorr.comp hN) (ε/2) (half_pos hε)
  filter_upwards [hApp 1 k _ (half_pos hε),hApp 2 k _ (half_pos hε),hLimEv,hCorrEv,
    hN.eventually (hR.eventually_ge_atTop 0),
    (hRatio.comp hN).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hN.eventually (eventually_gt_atTop (0:ℕ))] with n hE₁ hE₂ hL hC' hr hRatio' hN' i hi
  let W := N n
  let p := (P n i : Measure ℝ).real (Iic (θ W))
  let V := (1-p)^W
  let Z := (1-q W)^W
  have hW : 0 < (W:ℝ) := by exact_mod_cast hN'
  have hr₀ : 0 ≤ r W := hr
  have hr₁ : r W ≤ (W:ℝ) := by
    change r W/(W:ℝ)<1 at hRatio'
    exact ((div_lt_iff₀ hW).mp hRatio').le.trans_eq (one_mul _)
  have hPow : |V-Z| ≤ (W:ℝ)*|p-q W| :=
    abs_survival_pow_sub_le (measureReal_Iic_mem_unitInterval (P n i) (θ W))
      (measureReal_Iic_mem_unitInterval Q (θ W)) W
  have hE : |V-Z| < ε/2 := by
    refine hPow.trans_lt ?_
    have he := hE₁ i hi (θ W)
    change |(W:ℝ)^1*(p-q W)| < ε/2 at he
    rwa [pow_one,abs_mul,abs_of_nonneg hW.le] at he
  have hScl : |r W*(V-Z)| < ε/2 := by
    rw [abs_mul,abs_of_nonneg hr₀]
    refine (mul_le_mul_of_nonneg_left hPow hr₀).trans_lt ?_
    have he := hE₂ i hi (θ W)
    change |(W:ℝ)^2*(p-q W)| < ε/2 at he
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),pow_two,mul_assoc] at he
    exact (mul_le_mul_of_nonneg_right hr₁ (mul_nonneg hW.le (abs_nonneg _))).trans_lt he
  have hRef : |Z-G| < ε/2 := by simpa only [Real.dist_eq,Function.comp_def] using hL
  have hRef' : |r W*(Z-G)-K| < ε/2 := by simpa only [Real.dist_eq,Function.comp_def] using hC'
  dsimp only
  rw [independentSampleMinimumSurvival_eq_pow]
  change |V-G| < ε ∧ |r W*(V-G)-K| < ε
  refine ⟨(abs_sub_le V Z G).trans_lt ((add_lt_add hE hRef).trans_eq (by ring)),?_⟩
  rw [show r W*(V-G)-K = r W*(V-Z)+(r W*(Z-G)-K) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hScl hRef').trans_eq (by ring))

end NHBandPoisson
