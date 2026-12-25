module

public import NHBandPoisson.PoissonUnitSwitchCountMoments
public import NHBandPoisson.PoissonUnitSwitchClippedMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The covariance of the full unit-window counts decays exponentially.
The threshold covariance is controlled by both spatial separation and count tails. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

private theorem abs_prob_inter_sub_prod_le_left (A B : Set State) :
    |law.real (A ∩ B)-law.real A*law.real B| ≤ law.real A := by
  have hP : 0 ≤ law.real A*law.real B := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hQ : law.real A*law.real B ≤ law.real A := by
    calc
      _ ≤ law.real A * 1 :=
        mul_le_mul_of_nonneg_left (measureReal_le_one (μ := law) (s := B)) measureReal_nonneg
      _ = _ := mul_one _
  have hAB : law.real (A ∩ B) ≤ law.real A := measureReal_mono inter_subset_left
  have hAB₀ : 0 ≤ law.real (A ∩ B) := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 9000000 in
theorem abs_covariance_unitSwitchThresholdIndicator_le_mixed (a b : ℝ) (k l : ℕ) :
    |cov[unitSwitchThresholdIndicator a k,unitSwitchThresholdIndicator b l;law]| ≤
      4*Real.exp (4*Real.pi)*Real.exp (-(Real.pi*dist a b/32))*
        Real.exp (-(k:ℝ)/64)*Real.exp (-(l:ℝ)/64) := by
  let D := 4*Real.exp (4*Real.pi)
  let c := |cov[unitSwitchThresholdIndicator a k,unitSwitchThresholdIndicator b l;law]|
  let x := Real.pi*dist a b/16
  let y := (k:ℝ)/16
  let z := (l:ℝ)/16
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hx : c ≤ D*Real.exp (-x) := by
    refine (abs_covariance_unitSwitchThresholdIndicator_le a b k l).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp [D]
    gcongr
    linarith [Real.pi_pos]
  have hT (a : ℝ) (k : ℕ) : law.real {p | k < poissonUnitSwitchCount a p} ≤
      D*Real.exp (-(k:ℝ)/16) := by
    refine ((measureReal_mono (μ := law) (fun _ h ↦ Nat.le_of_lt h)).trans
      (real_poissonUnitSwitchCount_ge_le_simple_exp a k)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp [D]
    nlinarith [Real.exp_pos (4*Real.pi)]
  have hy : c ≤ D*Real.exp (-y) := by
    dsimp [c]
    rw [covariance_unitSwitchThresholdIndicator_eq]
    exact (abs_prob_inter_sub_prod_le_left _ _).trans (by simpa only [y,neg_div] using hT a k)
  have hz : c ≤ D*Real.exp (-z) := by
    dsimp [c]
    rw [covariance_unitSwitchThresholdIndicator_eq,inter_comm,mul_comm]
    exact (abs_prob_inter_sub_prod_le_left _ _).trans (by simpa only [z,neg_div] using hT b l)
  let m := max x (max y z)
  have hm : c ≤ D*Real.exp (-m) := by
    dsimp only [m]
    rcases le_total x (max y z) with h | h
    · rw [max_eq_right h]
      rcases le_total y z with h' | h'
      · rwa [max_eq_right h']
      · rwa [max_eq_left h']
    · rwa [max_eq_left h]
  calc
    c ≤ D*Real.exp (-m) := hm
    _ ≤ D*Real.exp (-(x/2+y/4+z/4)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
      have h₁ : x ≤ m := le_max_left _ _
      have h₂ : y ≤ m := (le_max_left y z).trans (le_max_right _ _)
      have h₃ : z ≤ m := (le_max_right y z).trans (le_max_right _ _)
      linarith
    _ = _ := by
      have he : -(x/2+y/4+z/4) = -(Real.pi*dist a b/32)+(-(k:ℝ)/64)+(-(l:ℝ)/64) := by
        dsimp [x,y,z]
        ring
      rw [he,Real.exp_add,Real.exp_add]
      dsimp [D]
      ring

private theorem tendsto_covariance_clippedPoissonUnitSwitchCount (a b : ℝ) :
    Tendsto (fun m : ℕ ↦ cov[clippedPoissonUnitSwitchCount m a,clippedPoissonUnitSwitchCount m b;law])
      atTop (𝓝 (cov[(fun p ↦ (poissonUnitSwitchCount a p:ℝ)),(fun p ↦ (poissonUnitSwitchCount b p:ℝ));law])) := by
  let X (a : ℝ) (p : State) : ℝ := poissonUnitSwitchCount a p
  have hInt (c : ℝ) : MemLp (X c) 2 law := memLp_real_poissonUnitSwitchCount c
  have hMean (c : ℝ) : Tendsto (fun m : ℕ ↦ ∫ p,clippedPoissonUnitSwitchCount m c p ∂law) atTop
      (𝓝 (∫ p,X c p ∂law)) := by
    change Tendsto _ atTop (𝓝 (∫ p,(poissonUnitSwitchCount c p:ℝ) ∂law))
    rw [integral_poissonUnitSwitchCount]
    exact tendsto_clippedPoissonUnitSwitchMean.congr fun m ↦ (integral_clippedPoissonUnitSwitchCount m c).symm
  have hMeas m : Measurable (fun p ↦ clippedPoissonUnitSwitchCount m a p*clippedPoissonUnitSwitchCount m b p) :=
    (measurable_clippedPoissonUnitSwitchCount m a).mul (measurable_clippedPoissonUnitSwitchCount m b)
  have hCross : Tendsto (fun m : ℕ ↦ ∫ p,clippedPoissonUnitSwitchCount m a p*
        clippedPoissonUnitSwitchCount m b p ∂law) atTop (𝓝 (∫ p,X a p*X b p ∂law)) := by
    apply tendsto_integral_of_dominated_convergence (fun p ↦ X a p*X b p)
      (fun m ↦ (hMeas m).aestronglyMeasurable) ((hInt a).integrable_mul (hInt b))
    · intro m
      apply ae_of_all
      intro p
      have hNN (c : ℝ) : 0 ≤ clippedPoissonUnitSwitchCount m c p := Nat.cast_nonneg _
      have hLe (c : ℝ) : clippedPoissonUnitSwitchCount m c p ≤ X c p := by
        change ((min m (poissonUnitSwitchCount c p):ℕ):ℝ) ≤ (poissonUnitSwitchCount c p:ℝ)
        exact_mod_cast min_le_right m (poissonUnitSwitchCount c p)
      rw [Real.norm_of_nonneg (mul_nonneg (hNN a) (hNN b))]
      exact mul_le_mul (hLe a) (hLe b) (hNN b) (Nat.cast_nonneg _)
    · apply ae_of_all
      intro p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (poissonUnitSwitchCount a p),
        eventually_ge_atTop (poissonUnitSwitchCount b p)] with m ha hb
      change X a p*X b p = clippedPoissonUnitSwitchCount m a p*clippedPoissonUnitSwitchCount m b p
      rw [clippedPoissonUnitSwitchCount,clippedPoissonUnitSwitchCount,min_eq_right ha,min_eq_right hb]
  change Tendsto _ atTop (𝓝 (cov[X a,X b;law]))
  rw [covariance_eq_sub (hInt a) (hInt b)]
  refine (hCross.sub ((hMean a).mul (hMean b))).congr ?_
  intro m
  exact (covariance_eq_sub (memLp_clippedPoissonUnitSwitchCount m a)
    (memLp_clippedPoissonUnitSwitchCount m b)).symm

set_option maxHeartbeats 9000000 in
theorem exists_abs_covariance_poissonUnitSwitchCount_le_exp :
    ∃ C > (0:ℝ), ∀ a b : ℝ,
      |cov[(fun p ↦ (poissonUnitSwitchCount a p:ℝ)),(fun p ↦ (poissonUnitSwitchCount b p:ℝ));law]| ≤
        C*Real.exp (-(Real.pi*dist a b/32)) := by
  let q (k : ℕ) := Real.exp (-(k:ℝ)/64)
  let Q := ∑' k, q k
  let D := 4*Real.exp (4*Real.pi)
  let C := D*Q^2+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hQ : Summable q := by
    convert Real.summable_exp_nat_mul_iff.mpr (show -(1/64:ℝ) < 0 by norm_num) using 1
    funext k
    dsimp [q]
    congr 1
    ring
  refine ⟨C,hC,?_⟩
  intro a b
  let A := D*Real.exp (-(Real.pi*dist a b/32))
  have hA : 0 ≤ A := mul_nonneg hD (Real.exp_nonneg _)
  have hClip (m : ℕ) :
      |cov[clippedPoissonUnitSwitchCount m a,clippedPoissonUnitSwitchCount m b;law]| ≤
        C*Real.exp (-(Real.pi*dist a b/32)) := by
    rw [funext (clippedPoissonUnitSwitchCount_eq_sum_indicators m a),
      funext (clippedPoissonUnitSwitchCount_eq_sum_indicators m b),
      covariance_fun_sum_fun_sum' (fun i _ ↦ memLp_unitSwitchThresholdIndicator a i)
        (fun j _ ↦ memLp_unitSwitchThresholdIndicator b j)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ abs_covariance_unitSwitchThresholdIndicator_le_mixed a b i j)).trans ?_
    let S := ∑ i ∈ Finset.range m, q i
    have hSum : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, A*q i*q j) = A*S^2 := by
      rw [pow_two]
      dsimp only [S]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,← Finset.mul_sum]
      ring
    change (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, A*q i*q j) ≤ _
    rw [hSum]
    have hS : S ≤ Q := hQ.sum_le_tsum _ (fun i _ ↦ Real.exp_nonneg _)
    have hS₀ : 0 ≤ S := Finset.sum_nonneg (fun i _ ↦ Real.exp_nonneg _)
    calc
      _ ≤ A*Q^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ hS 2) hA
      _ ≤ _ := by
        dsimp only [A,C]
        nlinarith [Real.exp_nonneg (-(Real.pi*dist a b/32))]
  exact le_of_tendsto (tendsto_covariance_clippedPoissonUnitSwitchCount a b).abs
    (Eventually.of_forall hClip)

end PlanarPoissonSample

end NHBandPoisson
