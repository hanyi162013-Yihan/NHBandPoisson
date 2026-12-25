module

public import NHBandPoisson.PathGibbsFiniteness
public import NHBandPoisson.PoissonRatioTilt

/-! Global estimates for dilation of the open-path potential. Each
increment contributes its positive part at one end of the bond and its
negative part at the other. Their sum is the absolute increment. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}

private theorem poisson_short_incident (f : Fin n → Fin (n+1)) (hf : Function.Injective f)
    (x : Fin n → ℝ) (b : Fin (n+1)) :
    (∑ i, if f i=b then Real.exp (x i) else 0) ≤
      Real.exp (∑ i, if f i=b then max (x i) 0 else 0) := by
  by_cases h : ∃ i, f i=b
  · obtain ⟨j,rfl⟩ := h
    simp only [hf.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  · push Not at h
    simp [h]

theorem poisson_short_potential_upper {Q : Fin (n+1) → ℝ}
    (hQ : ∀ b, Q b ∈ Icc (0:ℝ) 1) (x : Fin n → ℝ) :
    openPathPotential Q x ≤ (∑ i, |x i|) + (n+1:ℝ)*2 := by
  let A (b : Fin (n+1)) := ∑ i : Fin n, if i.succ=b then max (-x i) 0 else 0
  let B (b : Fin (n+1)) := ∑ i : Fin n, if i.castSucc=b then max (x i) 0 else 0
  have h₁ (b : Fin (n+1)) : 0 ≤ A b := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split
    · exact le_max_right _ _
    · rfl
  have h₂ (b : Fin (n+1)) : 0 ≤ B b := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split
    · exact le_max_right _ _
    · rfl
  have hR (b : Fin (n+1)) : openPathVertexRatio x b/3 ≤ Real.exp (A b+B b) := by
    have hL : openPathVertexLeft x b ≤ Real.exp (A b) :=
      poisson_short_incident Fin.succ (fun _ _ ↦ Fin.succ_inj.mp) (fun i ↦ -x i) b
    have hR : openPathVertexRight x b ≤ Real.exp (B b) :=
      poisson_short_incident Fin.castSucc (fun _ _ ↦ Fin.castSucc_inj.mp) x b
    have hA := hL.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (h₂ b)))
    have hB := hR.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (h₁ b)))
    have h₀ := Real.one_le_exp_iff.mpr (add_nonneg (h₁ b) (h₂ b))
    unfold openPathVertexRatio
    linarith only [hA,hB,h₀]
  have hV (b : Fin (n+1)) :
      ratioEnergy (Q b) (openPathVertexRatio x b) ≤ A b+B b+2 := by
    unfold ratioEnergy
    have hlog := Real.log_le_log (div_pos (openPathVertexRatio_pos x b)
      (by norm_num : (0:ℝ)<3)) (hR b)
    rw [Real.log_exp] at hlog
    refine add_le_add hlog ?_
    have hd := div_le_self (by norm_num : (0:ℝ)≤3) (one_le_openPathVertexRatio x b)
    exact (mul_le_mul_of_nonneg_left (show 3/openPathVertexRatio x b-1 ≤ 2 by linarith)
      (hQ b).1).trans (mul_le_of_le_one_left (by norm_num) (hQ b).2)
  have hA : (∑ b, A b) = ∑ i, max (-x i) 0 := by
    unfold A
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  have hB : (∑ b, B b) = ∑ i, max (x i) 0 := by
    unfold B
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  have hAbs (i : Fin n) : max (-x i) 0 + max (x i) 0 = |x i| := by
    rcases le_total 0 (x i) with h|h
    · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,zero_add,abs_of_nonneg h]
    · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,add_zero,abs_of_nonpos h]
  unfold openPathPotential
  refine (Finset.sum_le_sum fun b _ ↦ hV b).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hA,hB,← Finset.sum_add_distrib]
  simp [hAbs,nsmul_eq_mul]

theorem poisson_short_log_ratio (r j : Fin (n+1)) (x : Fin n → ℝ) :
    |probeLogRatio r j x| ≤ ∑ i, |x i| := by
  rw [probeLogRatio,openPathPrefixLog,openPathPrefixLog,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases h : i.val < r.val <;> by_cases h' : i.val < j.val <;> simp [h,h']

theorem poisson_short_dilation {Q : Fin (n+1) → ℝ} (hQ : ∀ b, Q b ∈ Icc (0:ℝ) 1)
    (x : Fin n → ℝ) :
    openPathPotential Q ((1/8:ℝ) • x) - openPathPotential Q x ≤
      5*(n+1:ℝ) - 3/8 * ∑ i, |x i| := by
  have hl := openPathPotential_lower Q x (fun b ↦ (hQ b).1) (fun b ↦ (hQ b).2)
  have hu := poisson_short_potential_upper hQ ((1/8:ℝ) • x)
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/8:ℝ)),
    ← Finset.mul_sum] at hu
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3))
    (show (0:ℝ) ≤ n+1 by positivity)
  linarith only [hl,hu,hlog]

end NHBandPoisson
