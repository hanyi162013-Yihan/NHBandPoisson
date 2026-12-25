module

public import NHBandPoisson.GinibreIndependentWindow
public import NHBandPoisson.GinibreAngularCovarianceSum
public import Mathlib.Probability.Moments.Variance

/-! Local functions of independent coordinates have summable
covariances when each function reads a bounded backward window. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem indepFun_crossover_backwardWindows {X : Type*} [MeasurableSpace X] [Zero X]
    (η : Measure X) [IsProbabilityMeasure η] {m : ℕ} (N : ℕ)
    (f : Fin m→(Fin m→X)→ℝ) (hf : ∀ i,Measurable (f i))
    (hRead : ∀ i z w,(∀ j : Fin m,i.val-N ≤ j.val → j.val ≤ i.val → z j=w j) → f i z=f i w)
    {i j : Fin m} (h : N < Nat.dist i.val j.val) :
    IndepFun (f i) (f j) (Measure.pi (fun _ : Fin m ↦ η)) := by
  classical
  let W (i : Fin m) := Finset.univ.filter (fun z : Fin m ↦ i.val-N ≤ z.val ∧ z.val ≤ i.val)
  have hDisj : Disjoint (W i) (W j) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨hi,hui⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hj,huj⟩ := (Finset.mem_filter.mp hv).2
    rcases le_total i.val j.val with h₁ | h₁
    · rw [Nat.dist_eq_sub_of_le h₁] at h
      omega
    · rw [Nat.dist_eq_sub_of_le_right h₁] at h
      omega
  refine indepFun_ginibreReadouts_of_disjoint_windows (W i) (W j) hDisj (hf i) (hf j) ?_ ?_
  · exact fun z w hEq ↦ hRead i z w fun u hu hv ↦
      hEq u (Finset.mem_filter.mpr ⟨Finset.mem_univ u,hu,hv⟩)
  · exact fun z w hEq ↦ hRead j z w fun u hu hv ↦
      hEq u (Finset.mem_filter.mpr ⟨Finset.mem_univ u,hu,hv⟩)

theorem memLp_and_integral_sq_crossoverCenteredLocalSum_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} (N : ℕ) (f : Fin m→X→ℝ) (hLp : ∀ i,MemLp (f i) 2 μ)
    (hInd : ∀ i j,N < Nat.dist i.val j.val → IndepFun (f i) (f j) μ)
    {B : ℝ} (hB : 0≤B) (hVar : ∀ i,variance (f i) μ≤B) :
    let F (x : X) := ∑ i,(f i x-∫ u,f i u ∂μ)
    MemLp F 2 μ ∧ (∫ x,(F x)^2 ∂μ)≤(m:ℝ)*((2:ℝ)^N*B)*4 := by
  intro F
  let g (i : Fin m) (x : X) := f i x-∫ u,f i u ∂μ
  have hg (i : Fin m) : MemLp (g i) 2 μ := (hLp i).sub (memLp_const _)
  have hSq (i : Fin m) : (∫ x,(g i x)^2 ∂μ)≤B := by
    change (∫ x,(f i x-∫ u,f i u ∂μ)^2 ∂μ)≤B
    rw [← variance_eq_integral (hLp i).aemeasurable]
    exact hVar i
  have hClose (i j : Fin m) : |∫ x,g i x*g j x ∂μ|≤B := by
    have hi := (memLp_two_iff_integrable_sq (hg i).aestronglyMeasurable).mp (hg i)
    have hj := (memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable).mp (hg j)
    have hp := (hg i).integrable_mul (hg j)
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x,‖g i x*g j x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x,((g i x)^2+(g j x)^2)/2 ∂μ := by
        refine integral_mono hp.norm ((hi.add hj).div_const 2) (fun x ↦ ?_)
        rw [Real.norm_eq_abs,abs_mul]
        nlinarith only [sq_nonneg (|g i x|-|g j x|),sq_abs (g i x),sq_abs (g j x)]
      _ = ((∫ x,(g i x)^2 ∂μ)+(∫ x,(g j x)^2 ∂μ))/2 := by
        rw [integral_div,integral_add hi hj]
      _ ≤ B := by linarith only [hSq i,hSq j]
  have hFar (i j : Fin m) (h : N < Nat.dist i.val j.val) : (∫ x,g i x*g j x ∂μ)=0 :=
    (hInd i j h).covariance_eq_zero (hLp i) (hLp j)
  have hCov (i j : Fin m) : |∫ x,g i x*g j x ∂μ|≤((2:ℝ)^N*B)*(1/2:ℝ)^(Nat.dist i.val j.val) := by
    by_cases h : N < Nat.dist i.val j.val
    · rw [hFar i j h,abs_zero]
      positivity
    · have hle : Nat.dist i.val j.val≤N := le_of_not_gt h
      have hPow := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) hle
      refine (hClose i j).trans ?_
      calc
        B = ((2:ℝ)^N*B)*(1/2:ℝ)^N := by
          rw [mul_right_comm,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hS := integral_sq_sum_le_of_ginibreGeometricCovariances μ g hg
    (mul_nonneg (pow_nonneg (by norm_num) _) hB) (by norm_num) (by norm_num) hCov
  refine ⟨?_,hS.trans_eq ?_⟩
  · simpa only [F,g,Finset.sum_apply] using memLp_finsetSum (s:=Finset.univ) (fun i _ ↦ hg i)
  · norm_num

end NHBandPoisson
