module

public import NHBandPoisson.KernelTransferBadCount
public import NHBandPoisson.KernelBadCountWidth

/-! Average the per-table drift under the normalized allocation law. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {k m : ℕ}

theorem exists_log_kernelReferenceTerminalMixture_derivative (hk : 0 < k) (z : ℂ)
    (δ ε η : ℝ) (hδ : 0 < δ) (hz : ‖z‖^2<1) (hε : 0 ≤ ε)
    (y : Fin (m+1) → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ≤1)
    (hCount : ∀ x ∈ kernelFeasibleTables (k+1) (m+1),
      (kernelTableBadTransferCount (k+1) δ (‖z‖^2) ε y x : ℝ) ≤
        1+2*kernelReferenceTableBadCount (k+1) (‖z‖^2) η x+2*kernelLargeIncrementCount η y) :
    ∃ D, HasDerivAt
        (fun t : ℝ ↦ Real.log (kernelReferenceTerminalMixture k hk z (fun e ↦ y e+t) θ)) D 0 ∧
      |D| ≤ ε*m+(14+kernelTransferRunCost δ) *
        (2+2*kernelLargeIncrementCount η y+
          2*∑ x ∈ kernelFeasibleTables (k+1) (m+1), kernelNormalizedTableWeight k hk z y θ x *
            kernelReferenceTableBadCount (k+1) (‖z‖^2) η x) := by
  let q := ‖z‖^2
  let W := k+1
  let S := kernelFeasibleTables W (m+1)
  let Z := kernelReferenceTerminalMixture k hk z y θ
  let A (t : ℝ) (x : KernelFullTable (m+1)) :=
    kernelReferenceTableAngleWeight k hk z (fun e ↦ y e+t) θ x
  let p := kernelNormalizedTableWeight k hk z y θ
  let w := kernelFeasibleTableReferenceWeight (n := m+1) W q
  let C := kernelTableDriftCost W δ q ε y
  let X := kernelReferenceTableBadCount (n := m+1) W q η
  let M := 14+kernelTransferRunCost δ
  let U := ε*m+M*(2+2*kernelLargeIncrementCount η y)
  have hZ : 0 < Z := kernelReferenceTerminalMixture_pos hk z y θ hθ hθ'
  have hM : 0 ≤ M := add_nonneg (by norm_num) (kernelTransferRunCost_nonneg hδ)
  have hw (x : KernelFullTable (m+1)) : 0 ≤ w x := kernelReferenceTableProduct_nonneg (by positivity) _ _ _
  have hA (x : KernelFullTable (m+1)) : 0 ≤ A 0 x := by
    simpa only [A,add_zero] using kernelReferenceTableAngleWeight_nonneg hk z y θ hθ hθ' x
  have hpEq (x : KernelFullTable (m+1)) : p x=w x*A 0 x/Z := by
    simp only [p,w,A,Z,W,q,kernelNormalizedTableWeight,add_zero]
  have hp (x : KernelFullTable (m+1)) : 0 ≤ p x := by
    rw [hpEq]
    exact div_nonneg (mul_nonneg (hw x) (hA x)) hZ.le
  have hpSum : ∑ x ∈ S, p x=1 := sum_kernelNormalizedTableWeight hk z y θ hθ hθ'
  choose D hD₁ hD₂ using fun x : KernelFullTable (m+1) ↦
    exists_kernelReferenceTableAngleWeight_derivative hk z δ ε hδ hz hε y x θ hθ hθ'
  have hEq (t : ℝ) : kernelReferenceTerminalMixture k hk z (fun e ↦ y e+t) θ =
      ∑ x ∈ S, w x*A t x := kernelReferenceTerminalMixture_eq_feasibleTableSum hk z _ θ
  have hDer : HasDerivAt (fun t : ℝ ↦ kernelReferenceTerminalMixture k hk z (fun e ↦ y e+t) θ)
      (∑ x ∈ S, w x*D x) 0 := by
    simpa only [hEq] using HasDerivAt.fun_sum (u := S) (fun x _ ↦ (hD₁ x).const_mul (w x))
  have hLog := hDer.log (by simpa only [add_zero] using hZ.ne')
  have hC (x : KernelFullTable (m+1)) (hx : x∈S) : C x≤U+(2*M)*X x := by
    have h := mul_le_mul_of_nonneg_left (hCount x hx) hM
    change ε*m+M*(1+kernelTableBadTransferCount W δ q ε y x)≤
      (ε*m+M*(2+2*kernelLargeIncrementCount η y))+(2*M)*X x
    change M*(kernelTableBadTransferCount W δ q ε y x : ℝ) ≤
      M*(1+2*X x+2*kernelLargeIncrementCount η y) at h
    linarith only [h]
  refine ⟨(∑ x ∈ S, w x*D x)/Z,by simpa only [Z,add_zero] using hLog,?_⟩
  calc
    |(∑ x ∈ S, w x*D x)/Z| = |∑ x ∈ S, w x*D x|/Z := by rw [abs_div,abs_of_nonneg hZ.le]
    _ ≤ (∑ x ∈ S, w x*(C x*A 0 x))/Z := by
      apply div_le_div_of_nonneg_right _ hZ.le
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [abs_mul,abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_left (by simpa only [A,add_zero] using hD₂ x) (hw x)
    _ = ∑ x ∈ S, C x*p x := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [hpEq]
      ring
    _ ≤ ∑ x ∈ S, (U+(2*M)*X x)*p x :=
      Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hC x hx) (hp x)
    _ = U+(2*M)*∑ x ∈ S, p x*X x := by
      simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hpSum,mul_one]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      unfold U M
      ring

end NHBandPoisson
