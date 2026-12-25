module

public import NHBandPoisson.PathBoundaryBarrier
public import NHBandPoisson.KernelTransferBadCount
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Fin.Rev

/-! Geometric boundary layers contribute a uniformly bounded total. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem sum_pathBondDepth_pow_le (n : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (hτ' : τ<1) :
    (∑ i : Fin n, τ^pathBondDepth i) ≤ 2/(1-τ) := by
  have hSum : (∑ i : Fin n, τ^i.val) ≤ 1/(1-τ) := by
    rw [Fin.sum_univ_eq_sum_range]
    apply (le_div_iff₀ (sub_pos.mpr hτ')).mpr
    rw [geom_sum_mul_neg]
    linarith only [pow_nonneg hτ n]
  have hRev : (∑ i : Fin n, τ^i.rev.val) = ∑ i : Fin n, τ^i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ τ^i.val)
  have h (i : Fin n) : τ^pathBondDepth i ≤ τ^i.val+τ^i.rev.val := by
    unfold pathBondDepth
    rw [show n-1-i.val=i.rev.val by rw [Fin.val_rev]; omega]
    rcases min_choice i.val i.rev.val with hn | hn <;> rw [hn]
    · exact le_add_of_nonneg_right (pow_nonneg hτ _)
    · exact le_add_of_nonneg_left (pow_nonneg hτ _)
  refine (Finset.sum_le_sum (fun i _ ↦ h i)).trans ?_
  rw [Finset.sum_add_distrib,hRev]
  exact (add_le_add hSum hSum).trans_eq (by ring)

theorem abs_le_of_pathBoundaryEnvelope {n : ℕ} {g K τ : ℝ} (y : Fin n → ℝ)
    (hK : 0≤K) (hτ : 0≤τ) (hτ' : τ≤1)
    (hy : ∀ e, |y e|≤g+K*τ^pathBondDepth e) (i : Fin n) : |y i|≤g+K := by
  exact (hy i).trans (add_le_add_right (mul_le_of_le_one_right hK (pow_le_one₀ hτ hτ')) g)

/-- If the interior floor is below half the tolerance, each large
increment can be charged to the summable geometric boundary layer. -/
theorem kernelLargeIncrementCount_le_pathBoundary {n : ℕ} {g K τ η : ℝ}
    (hK : 0≤K) (hτ : 0≤τ) (hτ' : τ<1) (hη : 0<η) (hg : g≤η/2)
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤g+K*τ^pathBondDepth e) :
    kernelLargeIncrementCount η y ≤ (2*K/η)*(2/(1-τ)) := by
  unfold kernelLargeIncrementCount
  calc
    _ ≤ ∑ e : Fin n, (2*K/η)*τ^pathBondDepth e := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : η < |y e|
      · rw [ite_eq_left h,div_mul_eq_mul_div,le_div_iff₀ hη,one_mul]
        linarith only [h,hy e,hg]
      · rw [ite_eq_right h]
        positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_pathBondDepth_pow_le n τ hτ hτ') (by positivity)

theorem add_cube_le_four_mul_sum_cube {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (a+b)^3 ≤ 4*(a^3+b^3) := by
  nlinarith only [mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)]

/-- Cubic errors over the path have a bulk contribution and a bounded
endpoint contribution. -/
theorem sum_cube_abs_le_pathBoundary {n : ℕ} {g K τ : ℝ}
    (hg : 0≤g) (hK : 0≤K) (hτ : 0≤τ) (hτ' : τ<1)
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤g+K*τ^pathBondDepth e) :
    (∑ e, |y e|^3) ≤ 4*(n : ℝ)*g^3+4*K^3*(2/(1-τ)) := by
  have H (e : Fin n) : |y e|^3 ≤ 4*g^3+(4*K^3)*τ^pathBondDepth e := by
    let b := τ^pathBondDepth e
    have hb : 0≤b := pow_nonneg hτ _
    have hb' : b≤1 := pow_le_one₀ hτ hτ'.le
    have hb3 : b^3≤b := by
      simpa using (pow_le_pow_of_le_one hb hb' (by norm_num : (1 : ℕ)≤3))
    calc
      _ ≤ (g+K*b)^3 := pow_le_pow_left₀ (abs_nonneg _) (hy e) _
      _ ≤ 4*(g^3+(K*b)^3) := add_cube_le_four_mul_sum_cube hg (mul_nonneg hK hb)
      _ = 4*g^3+(4*K^3)*b^3 := by ring
      _ ≤ _ := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_left hb3 (by positivity)
  refine (Finset.sum_le_sum (fun e _ ↦ H e)).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (sum_pathBondDepth_pow_le n τ hτ hτ')
    (show 0≤4*K^3 by positivity)
  linarith only [h]

end NHBandPoisson
