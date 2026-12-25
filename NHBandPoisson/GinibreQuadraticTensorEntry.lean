module

public import NHBandPoisson.GinibreQuadraticMatrixControl
public import NHBandPoisson.GinibreShiftedTensorTerms

/-! A local tensor entry inherits the quadratic product rule and a
uniform cubic remainder from the operator-norm bounds on its factors. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {F H : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H]
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix H H ℂ
local notation "P" => Matrix (F×H) (F×H) ℂ
local notation "s" => Matrix.scalar (Fin 1)

private theorem norm_scalar_fin_one (z : ℂ) : ‖(s z : Matrix (Fin 1) (Fin 1) ℂ)‖=‖z‖ := by
  rw [Matrix.scalar_apply,Matrix.l2_opNorm_diagonal]
  exact pi_norm_const z

private theorem ginibreQuadraticMatrixControl_scalar_entry {r C : ℝ} {x x₀ x₁ x₂ : M}
    (h : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂) (i j : F) :
    GinibreQuadraticMatrixControl r C (s (x i j)) (s (x₀ i j)) (s (x₁ i j)) (s (x₂ i j)) := by
  refine ⟨h.constant_nonneg,?_,?_,?_,?_⟩
  · rw [norm_scalar_fin_one]
    exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans h.norm_flat_le
  · rw [norm_scalar_fin_one]
    exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans h.norm_linear_le
  · rw [norm_scalar_fin_one]
    exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans h.norm_quadratic_le
  · rw [← map_sub,← map_sub,← map_sub,norm_scalar_fin_one]
    exact (norm_entry_le_ginibreL2OperatorNorm (x-x₀-x₁-x₂) i j).trans h.norm_remainder_le

set_option maxHeartbeats 10000000 in
theorem ginibreQuadraticMatrixControl_tensor_entry {r C D : ℝ} {x x₀ x₁ x₂ : M} {y y₀ y₁ y₂ : N}
    (hx : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂)
    (hy : GinibreQuadraticMatrixControl r D y y₀ y₁ y₂)
    (hr : 0≤r) (hr₁ : r≤1) (c : ℂ) (i j : F×H) :
    let T : P := c • (x ⊗ₖ y)
    let T₀ : P := c • (x₀ ⊗ₖ y₀)
    let T₁ : P := c • (x₀ ⊗ₖ y₁+x₁ ⊗ₖ y₀)
    let T₂ : P := c • (x₀ ⊗ₖ y₂+x₁ ⊗ₖ y₁+x₂ ⊗ₖ y₀)
    let K := 30*‖c‖*C*D
    ‖(T-T₀) i j‖≤K*r ∧ ‖T₁ i j‖≤K*r ∧
      ‖(T-T₀-T₁) i j‖≤K*r^2 ∧ ‖(T-T₀-T₁-T₂) i j‖≤K*r^3 := by
  intro T T₀ T₁ T₂ K
  let a := x i.1 j.1
  let a₀ := x₀ i.1 j.1
  let a₁ := x₁ i.1 j.1
  let a₂ := x₂ i.1 j.1
  let b := y i.2 j.2
  let b₀ := y₀ i.2 j.2
  let b₁ := y₁ i.2 j.2
  let b₂ := y₂ i.2 j.2
  let L := a₀*b₁+a₁*b₀
  let Q := a₀*b₂+a₁*b₁+a₂*b₀
  let E := a*b-a₀*b₀-L-Q
  let A := 10*C*D
  have hA : 0≤A := by unfold A; positivity [hx.constant_nonneg,hy.constant_nonneg]
  have hBound := (ginibreQuadraticMatrixControl_scalar_entry hx i.1 j.1).mul
    (ginibreQuadraticMatrixControl_scalar_entry hy i.2 j.2) hr hr₁
  have hB : GinibreQuadraticMatrixControl r A (s (a*b)) (s (a₀*b₀)) (s L) (s Q) := by
    simpa only [a,a₀,a₁,a₂,b,b₀,b₁,b₂,L,Q,A,← map_mul,← map_add] using hBound
  have hL : ‖L‖≤A*r := by simpa only [norm_scalar_fin_one] using hB.norm_linear_le
  have hQ : ‖Q‖≤A*r^2 := by simpa only [norm_scalar_fin_one] using hB.norm_quadratic_le
  have hE : ‖E‖≤A*r^3 := by simpa only [E,← map_sub,norm_scalar_fin_one] using hB.norm_remainder_le
  have h₂ : r^2≤r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have h₃ : r^3≤r^2 := by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr₁)]
  have hDelta : ‖E+Q‖≤2*A*r^2 := by
    exact (norm_add_le _ _).trans ((add_le_add hE hQ).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left h₃ hA]))
  have hAll : ‖E+Q+L‖≤3*A*r := by
    exact (norm_add_le _ _).trans ((add_le_add hDelta hL).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left h₂ hA]))
  change ‖c*(a*b)-c*(a₀*b₀)‖≤K*r ∧ ‖c*L‖≤K*r ∧
    ‖c*(a*b)-c*(a₀*b₀)-c*L‖≤K*r^2 ∧ ‖c*(a*b)-c*(a₀*b₀)-c*L-c*Q‖≤K*r^3
  rw [show c*(a*b)-c*(a₀*b₀)=c*(E+Q+L) by unfold E; ring,
    show c*(E+Q+L)-c*L=c*(E+Q) by ring,show c*(E+Q)-c*Q=c*E by ring]
  simp only [norm_mul]
  have hK : K=‖c‖*(3*A) := by unfold K A; ring
  rw [hK]
  exact ⟨(mul_le_mul_of_nonneg_left hAll (norm_nonneg _)).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans (by nlinarith only [mul_nonneg (norm_nonneg c) (mul_nonneg hA hr)]),
    (mul_le_mul_of_nonneg_left hDelta (norm_nonneg _)).trans (by nlinarith only [mul_nonneg (norm_nonneg c) (mul_nonneg hA (sq_nonneg r))]),
    (mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans (by nlinarith only [mul_nonneg (norm_nonneg c) (mul_nonneg hA (pow_nonneg hr 3))])⟩

end NHBandPoisson
