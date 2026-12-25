module

public import NHBandPoisson.GinibreAngularMixedCubic
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The mixed cubic has a quadratic Lipschitz bound, so discarding the
remote tail of a linear filter costs one power of its geometric decay. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem norm_trace_mulThree_le (A B C : M) :
    ‖(A*B*C).trace‖≤(k:ℝ)*‖A‖*‖B‖*‖C‖ := by
  refine (norm_trace_le_card_mul_ginibreMatrixOperatorNorm (A*B*C)).trans ?_
  change (k:ℝ)*‖A*B*C‖≤(k:ℝ)*‖A‖*‖B‖*‖C‖
  have h := (norm_mul_le (A*B) C).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le A B) (norm_nonneg C))
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans_eq (by ring)

private theorem norm_trace_mulThree_le_of_le (A B C : M) {a b c : ℝ}
    (ha : ‖A‖≤a) (hb : ‖B‖≤b) (hc : ‖C‖≤c) :
    ‖(A*B*C).trace‖≤(k:ℝ)*a*b*c := by
  have ha₀ : 0≤a := (norm_nonneg A).trans ha
  have hb₀ : 0≤b := (norm_nonneg B).trans hb
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg k
  exact (norm_trace_mulThree_le A B C).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hk) hb (norm_nonneg B)
      (mul_nonneg hk ha₀)) hc (norm_nonneg C) (mul_nonneg (mul_nonneg hk ha₀) hb₀))

private theorem norm_trace_mulThree_sub_le (A B C A' B' C' : M) {r d : ℝ}
    (hA : ‖A‖≤r ∧ ‖A'‖≤r ∧ ‖A-A'‖≤d)
    (hB : ‖B‖≤r ∧ ‖B'‖≤r ∧ ‖B-B'‖≤d)
    (hC : ‖C‖≤r ∧ ‖C'‖≤r ∧ ‖C-C'‖≤d) :
    ‖(A*B*C).trace-(A'*B'*C').trace‖≤3*(k:ℝ)*r^2*d := by
  have h : A*B*C-A'*B'*C'=(A-A')*B*C+A'*(B-B')*C+A'*B'*(C-C') := by
    noncomm_ring
  rw [← Matrix.trace_sub,h,Matrix.trace_add,Matrix.trace_add]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have h₁ : ‖((A-A')*B*C).trace‖≤(k:ℝ)*d*r*r :=
    norm_trace_mulThree_le_of_le _ _ _ hA.2.2 hB.1 hC.1
  have h₂ : ‖(A'*(B-B')*C).trace‖≤(k:ℝ)*r*d*r :=
    norm_trace_mulThree_le_of_le _ _ _ hA.2.1 hB.2.2 hC.1
  have h₃ : ‖(A'*B'*(C-C')).trace‖≤(k:ℝ)*r*r*d :=
    norm_trace_mulThree_le_of_le _ _ _ hA.2.1 hB.2.1 hC.2.2
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

theorem norm_ginibreAngularMixedCubic_sub_le (X Y U V : M) {r d : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hU : ‖U‖≤r) (hV : ‖V‖≤r)
    (hXU : ‖X-U‖≤d) (hYV : ‖Y-V‖≤d) :
    ‖ginibreAngularMixedCubic X Y-ginibreAngularMixedCubic U V‖≤6*(k:ℝ)*r^2*d := by
  let x := (X*Y^2).trace
  let y := (X^2*Y).trace
  let u := (U*V^2).trace
  let v := (U^2*V).trace
  have h : ginibreAngularMixedCubic X Y-ginibreAngularMixedCubic U V=(x-u)-(y-v) := by
    unfold ginibreAngularMixedCubic x y u v
    rw [Matrix.trace_sub,Matrix.trace_sub]
    abel
  rw [h]
  have h₁ : ‖x-u‖≤3*(k:ℝ)*r^2*d := by
    simpa only [x,u,pow_two,← Matrix.mul_assoc] using
      norm_trace_mulThree_sub_le X Y Y U V V ⟨hX,hU,hXU⟩ ⟨hY,hV,hYV⟩ ⟨hY,hV,hYV⟩
  have h₂ : ‖y-v‖≤3*(k:ℝ)*r^2*d := by
    simpa only [y,v,pow_two] using
      norm_trace_mulThree_sub_le X X Y U U V ⟨hX,hU,hXU⟩ ⟨hX,hU,hXU⟩ ⟨hY,hV,hYV⟩
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem norm_ginibreAngularMixedCubic_le (X Y : M) {r : ℝ} (hX : ‖X‖≤r) (hY : ‖Y‖≤r) :
    ‖ginibreAngularMixedCubic X Y‖≤2*(k:ℝ)*r^3 := by
  unfold ginibreAngularMixedCubic
  rw [Matrix.trace_sub]
  have h₁ : ‖(X*Y^2).trace‖≤(k:ℝ)*r*r*r := by
    rw [pow_two,← Matrix.mul_assoc]
    exact norm_trace_mulThree_le_of_le X Y Y hX hY hY
  have h₂ : ‖(X^2*Y).trace‖≤(k:ℝ)*r*r*r := by
    rw [pow_two]
    exact norm_trace_mulThree_le_of_le X X Y hX hX hY
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end NHBandPoisson
