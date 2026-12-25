module

public import NHBandPoisson.PoissonUnitSwitchClippedMoments

/-! The variance of a sum of clipped unit switch counts grows at most
linearly in the number of intervals for each clipping level. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def clippedPoissonSwitchSum (M n : ℕ) (p : State) : ℝ :=
  ∑ j ∈ Finset.range n, clippedPoissonUnitSwitchCount M (j:ℝ) p

theorem memLp_clippedPoissonSwitchSum (M n : ℕ) : MemLp (clippedPoissonSwitchSum M n) 2 law := by
  convert (memLp_finsetSum' (Finset.range n) (fun j _ ↦ memLp_clippedPoissonUnitSwitchCount M (j:ℝ))) using 1
  funext p
  simp [clippedPoissonSwitchSum]

theorem integral_clippedPoissonSwitchSum (M n : ℕ) :
    (∫ p, clippedPoissonSwitchSum M n p ∂law) = (n:ℝ)*clippedPoissonUnitSwitchMean M := by
  unfold clippedPoissonSwitchSum
  rw [integral_finsetSum (Finset.range n) (fun j _ ↦ (memLp_clippedPoissonUnitSwitchCount M (j:ℝ)).integrable (by norm_num))]
  simp only [integral_clippedPoissonUnitSwitchCount,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

private theorem summable_exp_neg_int_abs :
    Summable (fun k : ℤ ↦ Real.exp (-(Real.pi*|(k:ℝ)|/16))) := by
  have h : Summable (fun j : ℕ ↦ Real.exp (-(Real.pi*(j:ℝ)/16))) := by
    convert (Real.summable_exp_nat_mul_iff.mpr (by linarith [Real.pi_pos] : -(Real.pi/16)<0)) using 1
    funext j
    congr 1
    ring
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hAbs (j : ℕ) : |(j:ℝ)| = (j:ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,hAbs] using h

theorem exists_variance_clippedPoissonSwitchSum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M n : ℕ, Var[clippedPoissonSwitchSum M n;law] ≤ C*(n:ℝ)*(M:ℝ)^2 := by
  let g (k : ℤ) := Real.exp (-(Real.pi*|(k:ℝ)|/16))
  let G := ∑' k : ℤ, g k
  let A := 4*Real.exp (Real.pi/2)
  let C := A*G
  have hG : 0 ≤ G := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C,mul_nonneg hA hG,?_⟩
  intro M n
  have hRow (i : ℕ) : ∑ j ∈ Finset.range n, g ((i:ℤ)-(j:ℤ)) ≤ G := by
    classical
    let f (j : ℕ) := (i:ℤ)-(j:ℤ)
    have hf : Injective f := by
      intro j k h
      change (i:ℤ)-(j:ℤ) = (i:ℤ)-(k:ℤ) at h
      exact_mod_cast sub_right_inj.mp h
    change (∑ j ∈ Finset.range n, g (f j)) ≤ G
    rw [← Finset.sum_image (f := g) hf.injOn]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ (Real.exp_pos _).le) summable_exp_neg_int_abs
  rw [← covariance_self (memLp_clippedPoissonSwitchSum M n).aemeasurable]
  change cov[fun p ↦ ∑ j ∈ Finset.range n, clippedPoissonUnitSwitchCount M (j:ℝ) p,
    fun p ↦ ∑ j ∈ Finset.range n, clippedPoissonUnitSwitchCount M (j:ℝ) p;law] ≤ _
  rw [covariance_fun_sum_fun_sum' (fun (i : ℕ) _ ↦ memLp_clippedPoissonUnitSwitchCount M (i:ℝ))
      (fun (j : ℕ) _ ↦ memLp_clippedPoissonUnitSwitchCount M (j:ℝ))]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (M:ℝ)^2*(A*g ((i:ℤ)-(j:ℤ))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have he : dist (i:ℝ) (j:ℝ) = |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| := by
        rw [Real.dist_eq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      exact (le_abs_self _).trans (by
        simpa only [A,g,he] using abs_covariance_clippedPoissonUnitSwitchCount_le M (i:ℝ) (j:ℝ))
    _ ≤ ∑ _i ∈ Finset.range n, (M:ℝ)^2*(A*G) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [← Finset.mul_sum]
      gcongr
      exact hRow i
    _ = C*(n:ℝ)*(M:ℝ)^2 := by
      simp only [C,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

end NHBandPoisson.PlanarPoissonSample
