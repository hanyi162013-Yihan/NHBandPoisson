module

public import NHBandPoisson.GinibreCyclicJacobianBlocks
public import NHBandPoisson.GinibreJacobianLogDet

/-! The Jacobian determinant with a trace-free linear perturbation and two blocks per site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq K] in
private theorem ginibreFrobeniusSq_cyclicBlock_le
    (σ : I ≃ I) (B : I → Matrix K K ℝ) (w : I → ℝ)
    (hB : ∀ i a b, |B i a b|≤w i) :
    ginibreRealFrobeniusSq (ginibreCyclicJacobianBlock σ B) ≤
      (Fintype.card K:ℝ)^2*∑ i, (w i)^2 := by
  rw [ginibreRealFrobeniusSq_cyclicJacobianBlock,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold ginibreRealFrobeniusSq
  calc
    _ ≤ ∑ _b : K, ∑ _a : K, (w i)^2 := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro a _
      rw [← sq_abs (B i a b)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB i a b) _
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

private theorem abs_trace_cyclicJacobianBlock_le (A : Matrix I I ℝ)
    (σ : I ≃ I) (B : I → Matrix K K ℝ) (w : I → ℝ) {c : ℝ}
    (hc : 0≤c) (hA : ∀ i j, |A i j|≤c) (hB : ∀ i a, |B i a a|≤w i) :
    |((A ⊗ₖ (1:Matrix K K ℝ))*ginibreCyclicJacobianBlock σ B).trace| ≤
      c*(Fintype.card K:ℝ)*∑ i, w i := by
  rw [trace_ginibreKronecker_one_mul_cyclicJacobianBlock,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h : |(B i).trace|≤(Fintype.card K:ℝ)*w i := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply]
    calc
      _ ≤ ∑ a, |B i a a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : K, w i := Finset.sum_le_sum fun a _ ↦ hB i a
      _ = _ := by simp [nsmul_eq_mul]
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (hA _ _) h (abs_nonneg _) hc

theorem exists_ginibreCyclicJacobian_logCorrection_le [Nonempty I] [Nonempty K]
    (A₀ : Matrix I I ℝ) (prev : I ≃ I)
    (D₀ D₁ R₀ R₁ : I → Matrix K K ℝ) (w : I → ℝ)
    {b c δ : ℝ} (hb : 0≤b) (hc : 0≤c) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hw : ∀ i, 0≤w i ∧ w i≤δ)
    (hA : IsUnit (A₀ ⊗ₖ (1:Matrix K K ℝ)).det)
    (hA' : ‖(A₀ ⊗ₖ (1:Matrix K K ℝ))⁻¹‖≤c)
    (hSmall : c*(4*(Fintype.card K:ℝ)*b*δ)≤1/2)
    (hTrace : ∀ i, (D₀ i).trace=0 ∧ (D₁ i).trace=0)
    (hD : ∀ i a d, |D₀ i a d|≤b*w i ∧ |D₁ i a d|≤b*w i)
    (hR : ∀ i a d, |R₀ i a d|≤b*(w i)^2 ∧ |R₁ i a d|≤b*(w i)^2) :
    let A := A₀ ⊗ₖ (1:Matrix K K ℝ)
    let D := ginibreCyclicJacobianBlock (Equiv.refl I) D₀+ginibreCyclicJacobianBlock prev D₁
    let R := ginibreCyclicJacobianBlock (Equiv.refl I) R₀+ginibreCyclicJacobianBlock prev R₁
    let d : ℝ := Fintype.card K
    ∃ ε : ℝ, |ε| ≤ (2*c*d*b+32*c^2*d^2*b^2)*∑ i, (w i)^2 ∧
      |(A+D+R).det| = |A.det| * Real.exp ε := by
  let A := A₀ ⊗ₖ (1:Matrix K K ℝ)
  let D := ginibreCyclicJacobianBlock (Equiv.refl I) D₀+ginibreCyclicJacobianBlock prev D₁
  let R := ginibreCyclicJacobianBlock (Equiv.refl I) R₀+ginibreCyclicJacobianBlock prev R₁
  let d : ℝ := Fintype.card K
  let B := A₀⁻¹
  have hd : 0≤d := by dsimp [d]; positivity
  have hInv : A⁻¹=B ⊗ₖ (1:Matrix K K ℝ) := by dsimp [A,B]; rw [Matrix.inv_kronecker,inv_one]
  have hB (i j : I) : |B i j|≤c := by
    let a : K := Classical.choice inferInstance
    have h := (abs_entry_le_l2_norm_ginibreJacobian A⁻¹ (i,a) (j,a)).trans hA'
    rwa [hInv,Matrix.kronecker_apply,Matrix.one_apply,ite_eq_left rfl,mul_one] at h
  have hwSq (i : I) : (w i)^2≤w i := by
    rw [pow_two]
    exact mul_le_of_le_one_left (hw i).1 ((hw i).2.trans hδ₁)
  have hD₀ (i a j) : |D₀ i a j|≤b*w i := (hD i a j).1
  have hD₁ (i a j) : |D₁ i a j|≤b*w i := (hD i a j).2
  have hR₀ (i a j) : |R₀ i a j|≤b*w i :=
    (hR i a j).1.trans (mul_le_mul_of_nonneg_left (hwSq i) hb)
  have hR₁ (i a j) : |R₁ i a j|≤b*w i :=
    (hR i a j).2.trans (mul_le_mul_of_nonneg_left (hwSq i) hb)
  have hN (σ : I ≃ I) (T : I → Matrix K K ℝ) (hT : ∀ i a j, |T i a j|≤b*w i) :
      ‖ginibreCyclicJacobianBlock σ T‖≤d*(b*δ) :=
    l2_norm_ginibreCyclicJacobianBlock_le σ T (mul_nonneg hb hδ)
      (fun i a j ↦ (hT i a j).trans (mul_le_mul_of_nonneg_left (hw i).2 hb))
  have hE : ‖D+R‖≤4*d*b*δ := by
    unfold D R
    have h := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hN (Equiv.refl I) D₀ hD₀) (hN prev D₁ hD₁)))
      ((norm_add_le _ _).trans (add_le_add (hN (Equiv.refl I) R₀ hR₀) (hN prev R₁ hR₁))))
    exact h.trans_eq (by ring)
  have hOp : ‖A⁻¹*(D+R)‖≤1/2 := (norm_mul_le _ _).trans
    ((mul_le_mul hA' hE (norm_nonneg _) hc).trans hSmall)
  have hCancel : (A⁻¹*D).trace=0 := by
    dsimp only [D]
    rw [hInv,Matrix.mul_add,Matrix.trace_add,
      trace_ginibreKronecker_one_mul_cyclicJacobianBlock,trace_ginibreKronecker_one_mul_cyclicJacobianBlock]
    simp only [(hTrace _).1,(hTrace _).2,mul_zero,Finset.sum_const_zero,add_zero]
  have hRtrace : |(A⁻¹*R).trace| ≤ 2*c*d*b*∑ i, (w i)^2 := by
    dsimp only [R]
    rw [hInv,Matrix.mul_add,Matrix.trace_add]
    have h₀ := abs_trace_cyclicJacobianBlock_le B (Equiv.refl I) R₀ (fun i ↦ b*(w i)^2) hc hB
      (fun i a ↦ (hR i a a).1)
    have h₁ := abs_trace_cyclicJacobianBlock_le B prev R₁ (fun i ↦ b*(w i)^2) hc hB
      (fun i a ↦ (hR i a a).2)
    refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq ?_)
    rw [← Finset.mul_sum]
    change c*d*(b*∑ i, (w i)^2)+c*d*(b*∑ i, (w i)^2)=_
    ring
  let S := ∑ i, (w i)^2
  have hF (σ : I ≃ I) (T : I → Matrix K K ℝ) (hT : ∀ i a j, |T i a j|≤b*w i) :
      ginibreRealFrobeniusSq (ginibreCyclicJacobianBlock σ T) ≤ d^2*b^2*S := by
    refine (ginibreFrobeniusSq_cyclicBlock_le σ T (fun i ↦ b*w i)
      hT).trans_eq ?_
    simp only [mul_pow,← Finset.mul_sum]
    change d^2*(b^2*S)=d^2*b^2*S
    ring
  have hFrob : ginibreRealFrobeniusSq (D+R) ≤ 16*d^2*b^2*S := by
    unfold D R
    refine (ginibreRealFrobeniusSq_add_le _ _).trans ?_
    have h₀ := (ginibreRealFrobeniusSq_add_le _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hF (Equiv.refl I) D₀ hD₀) (hF prev D₁ hD₁)) (by norm_num))
    have h₁ := (ginibreRealFrobeniusSq_add_le _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hF (Equiv.refl I) R₀ hR₀) (hF prev R₁ hR₁)) (by norm_num))
    exact (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num)).trans_eq (by ring)
  have hRelF : ginibreRealFrobeniusSq (A⁻¹*(D+R)) ≤ 16*c^2*d^2*b^2*S := by
    refine (ginibreRealFrobeniusSq_mul_le _ _).trans ?_
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA' _) hFrob
      (ginibreRealFrobeniusSq_nonneg _) (sq_nonneg c)).trans_eq (by ring)
  obtain ⟨ε,hε,hDet⟩ := exists_ginibreJacobianPerturbation A D R hA hOp hCancel
  refine ⟨ε,hε.trans ?_,hDet⟩
  exact (add_le_add hRtrace (mul_le_mul_of_nonneg_left hRelF (by norm_num))).trans_eq (by
    change (2*c*d*b)*S+2*(16*c^2*d^2*b^2*S)=(2*c*d*b+32*c^2*d^2*b^2)*S
    ring)

end NHBandPoisson
