module

public import NHBandPoisson.GinibreQuantitativeStirling

/-! The flat compact factorial ratio has a uniform (O_k(L/n)) logarithmic error. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def ginibreFlatFactorialMoment (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((n+j).factorial:ℝ)/(j.factorial:ℝ)

def ginibreFlatCompactFactorialRatio (n L k : ℕ) : ℝ :=
  ginibreFlatFactorialMoment (n*L) k /
    ((L:ℝ)^(k*n*L)*(ginibreFlatFactorialMoment n k)^L)

def ginibreFlatLogFactorialError (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (ginibreStirlingLogError n+ginibreShiftedFactorialLogError n j)

def ginibreFlatLogFactorialConstant (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, Real.log (j.factorial:ℝ)

theorem ginibreFlatFactorialMoment_pos (n k : ℕ) : 0<ginibreFlatFactorialMoment n k :=
  Finset.prod_pos fun _ _ ↦ div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem ginibreFlatLogFactorialError_bounds {n : ℕ} (hn : 0<n) (k : ℕ) :
    0≤ginibreFlatLogFactorialError n k ∧
      ginibreFlatLogFactorialError n k≤(k:ℝ)*((k:ℝ)^2+1)/(n:ℝ) := by
  have hSt := ginibreStirlingLogError_bounds hn
  have hn' : (n:ℝ)>0 := by exact_mod_cast hn
  unfold ginibreFlatLogFactorialError
  refine ⟨Finset.sum_nonneg fun j _ ↦ add_nonneg hSt.1 (ginibreShiftedFactorialLogError_bounds hn j).1,?_⟩
  calc
    _ ≤ ∑ _j ∈ Finset.range k, ((k:ℝ)^2+1)/(n:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hJ : (j:ℝ)≤k := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hA : ginibreStirlingLogError n≤1/(n:ℝ) := by
        refine hSt.2.trans ?_
        rw [← one_div]
        exact (div_le_div_iff_of_pos_left zero_lt_one (show 0<12*(n:ℝ) by positivity) hn').mpr (by linarith)
      have hB := (ginibreShiftedFactorialLogError_bounds hn j).2.trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2) hn'.le)
      rw [add_div,add_comm ((k:ℝ)^2/(n:ℝ))]
      exact add_le_add hA hB
    _ = _ := by simp [nsmul_eq_mul,mul_div_assoc]

private theorem ginibre_sum_cast_range (k : ℕ) :
    (∑ j ∈ Finset.range k, (j:ℝ))=(k:ℝ)*((k:ℝ)-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem log_ginibreFlatFactorialMoment {n : ℕ} (hn : 0<n) (k : ℕ) :
    Real.log (ginibreFlatFactorialMoment n k) =
      ((k:ℝ)*(n:ℝ)+(k:ℝ)^2/2)*Real.log n-(k:ℝ)*(n:ℝ)
        +(k:ℝ)*Real.log (2*Real.pi)/2-ginibreFlatLogFactorialConstant k+
          ginibreFlatLogFactorialError n k := by
  have hFact (j : ℕ) :
      Real.log ((n+j).factorial:ℝ) =
        (n:ℝ)*Real.log n+Real.log n/2+(j:ℝ)*Real.log n-(n:ℝ)+Real.log (2*Real.pi)/2+
          (ginibreStirlingLogError n+ginibreShiftedFactorialLogError n j) := by
    unfold ginibreShiftedFactorialLogError
    have h := ginibreLogFactorial_eq_stirling hn
    linarith only [h]
  unfold ginibreFlatFactorialMoment ginibreFlatLogFactorialConstant ginibreFlatLogFactorialError
  rw [Real.log_prod (fun j _ ↦ div_ne_zero (by positivity) (by positivity))]
  have hLogDiv (j : ℕ) : Real.log (((n+j).factorial:ℝ)/(j.factorial:ℝ)) =
      Real.log ((n+j).factorial:ℝ)-Real.log (j.factorial:ℝ) :=
    Real.log_div (by positivity) (by positivity)
  simp_rw [hLogDiv]
  simp only [hFact,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,ginibre_sum_cast_range]
  ring

theorem log_ginibreFlatCompactFactorialRatio
    {n L : ℕ} (hn : 0<n) (hL : 0<L) (k : ℕ) :
    Real.log (ginibreFlatCompactFactorialRatio n L k) =
      (k:ℝ)^2/2*Real.log L+
        ((L:ℝ)-1)*(ginibreFlatLogFactorialConstant k-
          (k:ℝ)^2/2*Real.log n-(k:ℝ)*Real.log (2*Real.pi)/2)+
        (ginibreFlatLogFactorialError (n*L) k-(L:ℝ)*ginibreFlatLogFactorialError n k) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hF := ginibreFlatFactorialMoment_pos n k
  have hG := ginibreFlatFactorialMoment_pos (n*L) k
  unfold ginibreFlatCompactFactorialRatio
  rw [Real.log_div hG.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,log_ginibreFlatFactorialMoment (Nat.mul_pos hn hL),log_ginibreFlatFactorialMoment hn]
  push_cast
  rw [Real.log_mul hn'.ne' hL'.ne']
  ring

theorem abs_ginibreFlatCompactFactorialRatio_log_error
    {n L : ℕ} (hn : 0<n) (hL : 0<L) (k : ℕ) :
    |Real.log (ginibreFlatCompactFactorialRatio n L k)-
      ((k:ℝ)^2/2*Real.log L+
        ((L:ℝ)-1)*(ginibreFlatLogFactorialConstant k-
          (k:ℝ)^2/2*Real.log n-(k:ℝ)*Real.log (2*Real.pi)/2))| ≤
      (k:ℝ)*((k:ℝ)^2+1)*(L:ℝ)/(n:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hL' : (1:ℝ)≤L := by exact_mod_cast hL
  have hL₀ : (0:ℝ)<L := zero_lt_one.trans_le hL'
  obtain ⟨hEn,hEn'⟩ := ginibreFlatLogFactorialError_bounds hn k
  obtain ⟨hEl,hEl'⟩ := ginibreFlatLogFactorialError_bounds (Nat.mul_pos hn hL) k
  have hscaled := mul_le_mul_of_nonneg_left hEn' hL₀.le
  let C := (k:ℝ)*((k:ℝ)^2+1)
  have hC : 0≤C := by unfold C; positivity
  have hscaled' : (L:ℝ)*ginibreFlatLogFactorialError n k ≤ C*(L:ℝ)/(n:ℝ) :=
    hscaled.trans_eq (by unfold C; ring)
  have hel' : ginibreFlatLogFactorialError (n*L) k ≤ C*(L:ℝ)/(n:ℝ) := by
    have hErr : ginibreFlatLogFactorialError (n*L) k≤ C/((n:ℝ)*(L:ℝ)) := by
      simpa only [C,Nat.cast_mul] using hEl'
    have hM : (n:ℝ)≤(n:ℝ)*(L:ℝ) := le_mul_of_one_le_right hn'.le hL'
    exact hErr.trans ((div_le_div_of_nonneg_left hC hn' hM).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hC hL') hn'.le))
  change abs _ ≤ C*(L:ℝ)/(n:ℝ)
  rw [log_ginibreFlatCompactFactorialRatio hn hL,add_sub_cancel_left,abs_le]
  exact ⟨by linarith,by linarith [mul_nonneg hL₀.le hEn]⟩

end NHBandPoisson
