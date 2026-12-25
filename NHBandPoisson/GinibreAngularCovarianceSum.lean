module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Dist

/-! A geometric covariance envelope gives a variance proportional to
the number of angular increments in a window. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem sum_pow_ginibreLineDistance_le {m : ℕ} (i : Fin m) {r : ℝ} (hr₀ : 0≤r) (hr : r<1) :
    (∑ j : Fin m, r^(Nat.dist i.val j.val))≤2*(1-r)⁻¹ := by
  classical
  let lo := (Finset.univ : Finset (Fin m)).filter (fun j ↦ j ≤ i)
  let hi := (Finset.univ : Finset (Fin m)).filter (fun j ↦ ¬j ≤ i)
  have hSplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j ≤ i)
    (fun j ↦ r^(Nat.dist i.val j.val))
  rw [← hSplit,two_mul]
  apply add_le_add
  · change (∑ j∈lo, r^(Nat.dist i.val j.val))≤_
    let d (j : Fin m) := i.val-j.val
    have hd : Set.InjOn d (lo:Set (Fin m)) := by
      intro j hj v hv h
      have hj' : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
      have hv' : v.val ≤ i.val := (Finset.mem_filter.mp hv).2
      change i.val-j.val=i.val-v.val at h
      apply Fin.ext
      omega
    calc
      _ = ∑ n∈lo.image d, r^n := by
        rw [Finset.sum_image hd]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Nat.dist_eq_sub_of_le_right (Finset.mem_filter.mp hj).2]
      _ ≤ ∑' n : ℕ, r^n := (summable_geometric_of_lt_one hr₀ hr).sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = _ := tsum_geometric_of_lt_one hr₀ hr
  · change (∑ j∈hi, r^(Nat.dist i.val j.val))≤_
    let d (j : Fin m) := j.val-i.val
    have hd : Set.InjOn d (hi:Set (Fin m)) := by
      intro j hj v hv h
      have hj' : i.val≤j.val := (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
      have hv' : i.val≤v.val := (lt_of_not_ge (Finset.mem_filter.mp hv).2).le
      change j.val-i.val=v.val-i.val at h
      apply Fin.ext
      omega
    calc
      _ = ∑ n∈hi.image d, r^n := by
        rw [Finset.sum_image hd]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Nat.dist_eq_sub_of_le (lt_of_not_ge (Finset.mem_filter.mp hj).2).le]
      _ ≤ ∑' n : ℕ, r^n := (summable_geometric_of_lt_one hr₀ hr).sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = _ := tsum_geometric_of_lt_one hr₀ hr

theorem integral_sq_sum_le_of_ginibreGeometricCovariances {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m : ℕ} (X : Fin m → Ω → ℝ) (hX : ∀ j, MemLp (X j) 2 μ)
    {D r : ℝ} (hD : 0≤D) (hr₀ : 0≤r) (hr : r<1)
    (hCov : ∀ i j, |∫ x, X i x*X j x ∂μ|≤D*r^(Nat.dist i.val j.val)) :
    (∫ x, (∑ j, X j x)^2 ∂μ)≤(m:ℝ)*D*(2*(1-r)⁻¹) := by
  have hI (i j : Fin m) : Integrable (fun x ↦ X i x*X j x) μ := (hX i).integrable_mul (hX j)
  have hE (x : Ω) : (∑ j, X j x)^2=∑ i, ∑ j, X i x*X j x := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hE]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j)]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, D*r^(Nat.dist i.val j.val) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hCov i j)
    _ ≤ ∑ _ : Fin m, D*(2*(1-r)⁻¹) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_pow_ginibreLineDistance_le i hr₀ hr) hD
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end NHBandPoisson
