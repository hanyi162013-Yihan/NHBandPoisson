module

public import NHBandPoisson.CrossoverCholeskyMetric
public import NHBandPoisson.GinibreUnitaryHeatSummable
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The triangular root sum in Cholesky coordinates is the Weyl
drift. Its squared norm fixes the scalar Gaussian closure penalty. -/

@[expose] public noncomputable section

open ProbabilityTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

theorem sum_crossoverCholeskyRootDifferences (k : ℕ) (x : Fin k→ℝ) :
    (∑ i,∑ j,if j < i then 2*(x i-x j) else 0) =
      ∑ i,4*((i.val:ℝ)-ginibreWeylFrequencyCenter k)*x i := by
  have hIio (i : Fin k) : (∑ j : Fin k,if j < i then x i else 0)=(i.val:ℝ)*x i := by
    rw [← Finset.sum_filter]
    have h : Finset.univ.filter (fun j : Fin k ↦ j < i)=Finset.Iio i := by ext j; simp
    rw [h,Finset.sum_const,nsmul_eq_mul,Fin.card_Iio]
  have hIoi (i : Fin k) : (∑ j : Fin k,if i < j then x i else 0)=((k:ℝ)-1-i.val)*x i := by
    rw [← Finset.sum_filter]
    have h : Finset.univ.filter (fun j : Fin k ↦ i < j)=Finset.Ioi i := by ext j; simp
    rw [h,Finset.sum_const,nsmul_eq_mul,Fin.card_Ioi]
    have hi : i.val≤k-1 := by omega
    rw [Nat.cast_sub hi,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  have hSplit (i j : Fin k) : (if j < i then 2*(x i-x j) else 0) =
      2*((if j < i then x i else 0)-(if j < i then x j else 0)) := by
    split <;> simp
  calc
    _ = 2*((∑ i : Fin k,∑ j : Fin k,if j < i then x i else 0)-
        (∑ i : Fin k,∑ j : Fin k,if j < i then x j else 0)) := by
      simp only [hSplit,← Finset.mul_sum,Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.sum_comm (f:=fun i j : Fin k ↦ if j < i then x j else 0)]
      simp only [hIio,hIoi]
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold ginibreWeylFrequencyCenter
      ring

private theorem sum_range_crossover_real (n : ℕ) :
    (∑ i∈Finset.range n,(i:ℝ))=(n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

private theorem sum_range_crossover_real_sq (n : ℕ) :
    (∑ i∈Finset.range n,(i:ℝ)^2)=(n:ℝ)*((n:ℝ)-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem ginibreWeylZeroEnergy_closed (k : ℕ) :
    ginibreWeylZeroEnergy k=(k:ℝ)*((k:ℝ)^2-1)/12 := by
  unfold ginibreWeylZeroEnergy
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i:ℝ)-ginibreWeylFrequencyCenter k)^2)]
  let c := ginibreWeylFrequencyCenter k
  change (∑ i∈Finset.range k,((i:ℝ)-c)^2)=_
  have h (i : ℕ) : ((i:ℝ)-c)^2=(i:ℝ)^2-(2*c)*(i:ℝ)+c^2 := by ring
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,sum_range_crossover_real,sum_range_crossover_real_sq]
  unfold c ginibreWeylFrequencyCenter
  ring

theorem exp_crossoverWeyl_closure_penalty (k : ℕ) (τ : ℝ) :
    Real.exp (-(3*τ/2)*ginibreWeylZeroEnergy k/2) =
      Real.exp (-τ*(k:ℝ)*((k:ℝ)^2-1)/16) := by
  rw [ginibreWeylZeroEnergy_closed]
  congr 1
  ring

private theorem gaussianPDFReal_choleskyDrift_ratio {T : ℝ} (hT : 0<T) (ρ : ℝ) :
    gaussianPDFReal (T*ρ/2) (T/4).toNNReal 0/gaussianPDFReal 0 (T/4).toNNReal 0 =
      Real.exp (-T*ρ^2/2) := by
  have ht : 0<T/4 := by positivity
  have hFront : (Real.sqrt (2*Real.pi*(T/4)))⁻¹≠0 := by positivity
  simp only [gaussianPDFReal,Real.coe_toNNReal _ ht.le,sub_zero,zero_pow (by decide : (2:ℕ)≠0),
    neg_zero,zero_div,Real.exp_zero]
  rw [mul_div_mul_left _ _ hFront,div_one]
  congr 1
  field_simp [hT.ne']
  ring

theorem crossoverCholeskyDiagonalGaussian_returnDensity_ratio {T : ℝ} (hT : 0<T) (k : ℕ) :
    ((∏ i : Fin k,gaussianPDFReal (T*((i.val:ℝ)-ginibreWeylFrequencyCenter k)/2) (T/4).toNNReal 0)/
      ∏ _ : Fin k,gaussianPDFReal 0 (T/4).toNNReal 0) =
      Real.exp (-T*ginibreWeylZeroEnergy k/2) := by
  rw [← Finset.prod_div_distrib]
  simp only [gaussianPDFReal_choleskyDrift_ratio hT,← Real.exp_sum]
  apply congrArg Real.exp
  rw [ginibreWeylZeroEnergy,Finset.mul_sum,Finset.sum_div]

end NHBandPoisson
