module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The negative real dilation parameter in Appendix E allows the off-diagonal
terms of two Hilbert-space norms to cancel. -/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace NHBandPoisson

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sq_norm_weighted_sum_sub_of_cross {a b : I → E} (v : I → ℂ) (t : ℝ)
    (hcross : ∀ i j, i ≠ j → ⟪a i,a j⟫_ℂ = (t:ℂ)*⟪b j,b i⟫_ℂ) :
    ‖∑ i, v i • a i‖^2 - t*‖∑ i, conj (v i) • b i‖^2 =
      ∑ i, ‖v i‖^2*(‖a i‖^2 - t*‖b i‖^2) := by
  classical
  let A := ∑ i, v i • a i
  let B := ∑ i, conj (v i) • b i
  let F (i j : I) : ℂ := conj (v i)*v j*⟪a i,a j⟫_ℂ
  let G (i j : I) : ℂ := v j*conj (v i)*⟪b j,b i⟫_ℂ
  have hA : ⟪A,A⟫_ℂ = ∑ i, ∑ j, F i j := by
    rw [Finset.sum_comm]
    simp only [A,F,inner_sum,sum_inner,inner_smul_left,inner_smul_right,Finset.mul_sum,
      mul_assoc,mul_left_comm]
  have hB : ⟪B,B⟫_ℂ = ∑ i, ∑ j, G i j := by
    simp only [B,G,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
      Complex.conj_conj,Finset.mul_sum,mul_assoc,mul_left_comm]
  have hCancel : ⟪A,A⟫_ℂ - (t:ℂ)*⟪B,B⟫_ℂ =
      ∑ i, (‖v i‖:ℂ)^2*((‖a i‖:ℂ)^2 - (t:ℂ)*(‖b i‖:ℂ)^2) := by
    rw [hA,hB,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have hv : conj (v i)*v i = (‖v i‖:ℂ)^2 := by
        rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow]
      have ha : ⟪a i,a i⟫_ℂ = (‖a i‖:ℂ)^2 :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a i)
      have hb : ⟪b i,b i⟫_ℂ = (‖b i‖:ℂ)^2 :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (b i)
      simp only [F,G]
      rw [ha,hb,mul_comm (v i) (conj (v i)),hv]
      ring
    · intro j _ hji
      simp only [F,G,hcross i j hji.symm]
      ring
  have hReal := congrArg Complex.re hCancel
  have hAR : ‖A‖^2 = (⟪A,A⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) A
  have hBR : ‖B‖^2 = (⟪B,B⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) B
  change ‖A‖^2 - t*‖B‖^2 = _
  simpa only [Complex.sub_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.re_sum, ← hAR, ← hBR,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul] using hReal

theorem sq_norm_weighted_pairSum_le {a b : I → E} (N : I → ℝ)
    (v : I → ℂ) (x : E) (t : ℝ) (ht : t≤0)
    (ha : ∀ i, ‖a i‖≤N i*‖x‖) (hb : ∀ i, ‖b i‖≤N i*‖x‖)
    (hcross : ∀ i j, i ≠ j → ⟪a i,a j⟫_ℂ = (t:ℂ)*⟪b j,b i⟫_ℂ) :
    ‖∑ i, v i • a i‖^2 ≤ (1-t)*(∑ i, ‖v i‖^2*(N i)^2)*‖x‖^2 := by
  have hEq := sq_norm_weighted_sum_sub_of_cross v t hcross
  calc
    ‖∑ i, v i • a i‖^2
      ≤ ‖∑ i, v i • a i‖^2 - t*‖∑ i, conj (v i) • b i‖^2 :=
        by
          have hn : t*‖∑ i, conj (v i) • b i‖^2≤0 :=
            mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)
          linarith only [hn]
    _ = ∑ i, ‖v i‖^2*(‖a i‖^2 - t*‖b i‖^2) := hEq
    _ ≤ ∑ i, ‖v i‖^2*((N i*‖x‖)^2 - t*(N i*‖x‖)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [sub_eq_add_neg,sub_eq_add_neg,← neg_mul,← neg_mul]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2) (neg_nonneg.mpr ht))
    _ = (1-t)*(∑ i, ‖v i‖^2*(N i)^2)*‖x‖^2 := by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring)

theorem sq_norm_weighted_operatorSum_le [CompleteSpace E] (T : I → E →L[ℂ] E)
    (v : I → ℂ) (x : E) (t : ℝ) (ht : t≤0)
    (hcross : ∀ i j, i ≠ j →
      ⟪T i x,T j x⟫_ℂ = (t:ℂ)*⟪(T j).adjoint x,(T i).adjoint x⟫_ℂ) :
    ‖∑ i, v i • T i x‖^2 ≤ (1-t)*(∑ i, ‖v i‖^2*‖T i‖^2)*‖x‖^2 := by
  apply sq_norm_weighted_pairSum_le (fun i ↦ ‖T i‖) v x t ht
    (fun i ↦ (T i).le_opNorm x) _ hcross
  intro i
  simpa only [ContinuousLinearMap.adjoint.norm_map] using (T i).adjoint.le_opNorm x

end NHBandPoisson
