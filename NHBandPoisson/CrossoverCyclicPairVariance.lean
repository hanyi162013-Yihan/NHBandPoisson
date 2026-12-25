module

public import NHBandPoisson.GinibreIndependentWindow
public import NHBandPoisson.SquareMomentComparison

/-! A pair score at cyclic lag (d) shares coordinates with at most
three pairs. Its centered sum has variance at most linear in length. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {X : Type*} [MeasurableSpace X] [Zero X]
local notation "J" => Fin (l+1)

set_option maxHeartbeats 4500000 in
theorem variance_sum_crossoverCyclicPair_le (η : Measure X) [IsProbabilityMeasure η]
    (d : J) (f : X→X→ℝ)
    (hf : Measurable (fun p : X×X ↦ f p.1 p.2))
    (hL : ∀ i : J,MemLp (fun x : J→X ↦ f (x i) (x (i+d))) 2 (Measure.pi (fun _ : J ↦ η)))
    {B : ℝ} (hB : 0≤B)
    (hV : ∀ i : J,variance (fun x : J→X ↦ f (x i) (x (i+d))) (Measure.pi (fun _ : J ↦ η))≤B) :
    variance (fun x : J→X ↦ ∑ i,f (x i) (x (i+d))) (Measure.pi (fun _ : J ↦ η))≤
      (l+1:ℝ)*(3*B) := by
  let μ := Measure.pi (fun _ : J ↦ η)
  let A (i : J) (x : J→X) := f (x i) (x (i+d))
  let N (i : J) : Finset J := {i,i+d,i-d}
  have hM (i : J) : Measurable (A i) := by
    have h : Measurable (fun x : J→X ↦ (x i,x (i+d))) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply (i+d))
    exact hf.comp h
  have hCov (i j : J) : cov[A i,A j;μ]≤B := by
    refine (le_abs_self _).trans ((abs_covariance_le_sqrt_variance_prod (hL i) (hL j)).trans ?_)
    calc
      _ ≤ Real.sqrt B*Real.sqrt B := by
        apply mul_le_mul (Real.sqrt_le_sqrt (hV i)) (Real.sqrt_le_sqrt (hV j))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hB
  have hZero (i j : J) (hj : j∉N i) : cov[A i,A j;μ]=0 := by
    have h₀ : j≠i := fun h ↦ hj (by simp [N,h])
    have h₁ : j≠i+d := fun h ↦ hj (by simp [N,h])
    have h₂ : j+d≠i := fun h ↦ hj (by simp only [N,Finset.mem_insert,Finset.mem_singleton,
      show j=i-d from eq_sub_of_add_eq h,or_true])
    have h₃ : j+d≠i+d := fun h ↦ h₀ (add_right_cancel h)
    have hDisj : Disjoint ({i,i+d}:Finset J) {j,j+d} := by
      refine Finset.disjoint_left.mpr ?_
      intro u hu hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with rfl|rfl
      · exact hv.elim (fun he ↦ h₀ he.symm) (fun he ↦ h₂ he.symm)
      · exact hv.elim (fun he ↦ h₁ he.symm) (fun he ↦ h₃ he.symm)
    have hRead (p : J) (x y : J→X) (h : ∀ u∈({p,p+d}:Finset J),x u=y u) : A p x=A p y := by
      unfold A
      rw [h p (by simp),h (p+d) (by simp)]
    exact (indepFun_ginibreReadouts_of_disjoint_windows _ _ hDisj (hM i) (hM j)
      (hRead i) (hRead j)).covariance_eq_zero (hL i) (hL j)
  change variance (fun x ↦ ∑ i,A i x) μ≤_
  rw [variance_fun_sum hL]
  calc
    _ ≤ ∑ _i : J,3*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_subset (Finset.subset_univ (N i)) (fun j _ hj ↦ hZero i j hj)]
      calc
        _ ≤ ∑ _j ∈ N i,B := Finset.sum_le_sum fun j _ ↦ hCov i j
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_three) hB
    _ = _ := by simp [nsmul_eq_mul,Nat.cast_succ]

end NHBandPoisson
