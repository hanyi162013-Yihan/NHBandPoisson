module

public import NHBandPoisson.CrossoverPhysicalTraceLimit
public import Mathlib.Analysis.Matrix.Normed

/-! A row-sum resolvent estimate controls the change of ordinary trace
when the physical augmented inverse is frozen at its flat value. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology BigOperators Kronecker Matrix.Norms.Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem crossover_row_sum_le_linftyNorm (A : M) (i : I) : (∑ j,‖A i j‖)≤‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := NNReal.coe_le_coe.mpr (Finset.le_sup (f:=fun i : I ↦ ∑ j,‖A i j‖₊) (Finset.mem_univ i))
  simpa only [NNReal.coe_sum,coe_nnnorm] using h

theorem crossover_linftyNorm_le_of_row_sums (A : M) {C : ℝ} (hC : 0≤C)
    (hA : ∀ i, (∑ j,‖A i j‖)≤C) : ‖A‖≤C := by
  rw [Matrix.linfty_opNorm_def]
  rw [← Real.coe_toNNReal _ hC]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le_iff.mpr
  intro i _
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_sum,coe_nnnorm,Real.coe_toNNReal _ hC] using hA i

theorem norm_trace_mul_le_crossover_linftyNorm (A E : M) {e : ℝ}
    (he : 0≤e) (hE : ∀ i j,‖E i j‖≤e) :
    ‖(A*E).trace‖≤(Fintype.card I:ℝ)*‖A‖*e := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  calc
    _ ≤ ∑ i, ∑ j, ‖A i j‖*‖E j i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    _ ≤ ∑ _i : I, ‖A‖*e := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hE j i) (norm_nonneg _))).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (crossover_row_sum_le_linftyNorm A i) he
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem crossover_linftyNorm_inverse_sub_le (A G : M) (hA : IsUnit A.det) (hG : IsUnit G.det)
    {K η : ℝ} (hK : 0≤K) (hη : 0≤η) (hA' : ‖A⁻¹‖≤K) (he : ‖G-A‖≤η)
    (hSmall : K*η≤1/2) :
    ‖G⁻¹-A⁻¹‖≤2*K^2*η := by
  have hDiff : G⁻¹-A⁻¹= -(A⁻¹*(G-A)*G⁻¹) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc A⁻¹ G G⁻¹,Matrix.mul_nonsing_inv _ hG,
      Matrix.mul_one,Matrix.nonsing_inv_mul _ hA,Matrix.one_mul,neg_sub]
  have hNorm : ‖G⁻¹-A⁻¹‖≤(K*η)*‖G⁻¹‖ := by
    rw [hDiff,norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul hA' he (norm_nonneg _) hK)) (norm_nonneg _))
  have hG' : ‖G⁻¹‖≤2*K := by
    have h := (norm_add_le (G⁻¹-A⁻¹) A⁻¹)
    rw [sub_add_cancel] at h
    have h' := mul_le_mul_of_nonneg_right hSmall (norm_nonneg G⁻¹)
    linarith only [h,hA',hNorm,h']
  exact (hNorm.trans (mul_le_mul_of_nonneg_left hG' (mul_nonneg hK hη))).trans_eq (by ring)

theorem norm_trace_crossover_inverse_replacement_le
    (A G E : M) (hA : IsUnit A.det) (hG : IsUnit G.det)
    {K η e : ℝ} (hK : 0≤K) (hη : 0≤η) (he : 0≤e) (hA' : ‖A⁻¹‖≤K)
    (hG' : ‖G-A‖≤η) (hSmall : K*η≤1/2) (hE : ∀ i j,‖E i j‖≤e) :
    ‖(G⁻¹*E).trace-(A⁻¹*E).trace‖≤2*(Fintype.card I:ℝ)*K^2*η*e := by
  rw [← Matrix.trace_sub,← Matrix.sub_mul]
  refine (norm_trace_mul_le_crossover_linftyNorm _ _ he hE).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (crossover_linftyNorm_inverse_sub_le A G hA hG hK hη hA' hG' hSmall) (Nat.cast_nonneg _)) he
      ).trans_eq (by ring)

theorem tendsto_trace_crossover_inverse_replacement
    {I : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    (A G E : ∀ n,Matrix (I n) (I n) ℂ) {K B : ℝ} (hK : 0≤K) (hB : 0≤B)
    (hUnits : ∀ᶠ n in atTop, IsUnit (A n).det ∧ IsUnit (G n).det)
    (hA : ∀ᶠ n in atTop, ‖(A n)⁻¹‖≤K)
    (hG : Tendsto (fun n ↦ ‖G n-A n‖) atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop,∀ i j,‖E n i j‖≤B/(Fintype.card (I n):ℝ))
    (hNe : ∀ n,Nonempty (I n)) :
    Tendsto (fun n ↦ ((G n)⁻¹*E n).trace-((A n)⁻¹*E n).trace) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hSmall : ∀ᶠ n in atTop,K*‖G n-A n‖≤1/2 := by
    have h := hG.const_mul K
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  have hLimit : Tendsto (fun n ↦ (2*K^2*B)*‖G n-A n‖) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hG.const_mul (2*K^2*B)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hLimit
  filter_upwards [hUnits,hA,hSmall,hE] with n hn ha hSmall he
  let _ : Nonempty (I n) := hNe n
  have hCard : (Fintype.card (I n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  refine (norm_trace_crossover_inverse_replacement_le (A n) (G n) (E n) hn.1 hn.2 hK
    (norm_nonneg _) (by positivity) ha le_rfl hSmall he).trans_eq ?_
  field_simp

end NHBandPoisson
