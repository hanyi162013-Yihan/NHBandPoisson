module

public import NHBandPoisson.PoissonPathRatios
public import NHBandPoisson.GrowingDensityPinnedBranchMass

/-! Section 4.1, Step 2. Tilting by either sign of the half moment
changes the logarithmic Lipschitz constant by at most two. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeLogRatio_lipschitz (r j : Fin (n+1)) (x y : Fin n → ℝ) :
    |probeLogRatio r j x - probeLogRatio r j y| ≤ 2 * ∑ i,|x i - y i| := by
  have h (b : Fin (n+1)) :
      |openPathPrefixLog x b - openPathPrefixLog y b| ≤ ∑ i,|x i - y i| := by
    rw [openPathPrefixLog,openPathPrefixLog,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hi : i.val < b.val <;> simp [hi]
  unfold probeLogRatio
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h r) (h j))

def probeTiltLog (W : ℕ) (r j : Fin (n+1)) (b : Bool) (q p : ℝ) (y : Fin n → ℝ) :=
  Real.log (growingDensityPinnedBranchPrefactor W r b q y) + -p * probeLogRatio r j y

theorem measurable_probeTiltLog (hW : 2≤W) (r j : Fin (n+1)) (b : Bool)
    {δ q : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ)) (p : ℝ) :
    Measurable (probeTiltLog W r j b q p) :=
  (continuous_log_growingDensityPinnedBranchPrefactor hW r b hq.1 hδ hq.2 hw).measurable.add
    ((continuous_probeLogRatio r j).measurable.const_mul _)

theorem probeTiltLog_le (hW : 2≤W) (r j : Fin (n+1)) (b : Bool)
    {δ q p : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ))
    (hp : |p|≤1) (x y : Fin n → ℝ) :
    probeTiltLog W r j b q p x - probeTiltLog W r j b q p y ≤ 22 * ∑ i, |x i - y i| := by
  have hl := log_growingDensityPinnedBranchPrefactor_sub_le hW r b hq.1 hδ hq.2 hw x y
  have ht : -p * (probeLogRatio r j x - probeLogRatio r j y) ≤ 2 * ∑ i,|x i - y i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (probeLogRatio_lipschitz r j x y)
  unfold probeTiltLog
  linarith only [hl,ht]

theorem probeTiltLog_coordinate (hW : 2≤W) (r j : Fin (n+1)) (b : Bool)
    {δ q p : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ))
    (hp : |p|≤1) (i : Fin n) (x : Fin n → ℝ) (a : ℝ) :
    probeTiltLog W r j b q p x - probeTiltLog W r j b q p (openPathCoordinateShift x i a)
      ≤ 22 * |a| := by
  have he (l : Fin n) : |x l - openPathCoordinateShift x i a l| = if l = i then |a| else 0 := by
    by_cases hl : l=i
    · subst l; simp [openPathCoordinateShift]
    · simp [openPathCoordinateShift,hl]
  have h := probeTiltLog_le hW r j b hδ hq hw hp x (openPathCoordinateShift x i a)
  simpa only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

theorem probeTiltLog_finite (hW : 45≤W) (r j : Fin (n+1)) (b : Bool)
    {δ q p u : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ))
    (hp : |p|≤1) (hu : u ∈ Icc (0:ℝ) 1) :
    (∫⁻ y,openPathGibbsWeight (growingDensityPinEnergyCoefficient r q u) W
      (probeTiltLog W r j b q p) y) ≠ ∞ := by
  have hQ (i) := growingDensityPinEnergyCoefficient_mem_Icc r i hq hu
  have hg : (22:ℝ) < W/2 := by linarith [show (45:ℝ) ≤ W by exact_mod_cast hW]
  refine openPathGibbsWeight_lintegral_ne_top _ (fun i ↦ (hQ i).1)
    (fun i ↦ (hQ i).2.trans (by linarith)) (by positivity) hg ?_
  intro x
  simpa only [Pi.zero_apply,sub_zero] using probeTiltLog_le (by omega : 2≤W) r j b hδ hq hw hp x 0

end NHBandPoisson

