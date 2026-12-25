module

public import NHBandPoisson.GinibreAffineMatrixControl
public import NHBandPoisson.GinibreFlatShiftedTrace

/-! A pair of local factors contributes its product rule to the flat trace. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker BigOperators

namespace NHBandPoisson

variable {l : ℕ} {F H : Type*} [Fintype F] [Fintype H] [DecidableEq F] [DecidableEq H]
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix H H ℂ
local notation "P" => Matrix (F × H) (F × H) ℂ

theorem trace_ginibreFlatShiftedBlock_tensor_linear (a c : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (s t : Bool) (d : J) (A₀ : M) (B₀ : N) (A₁ : J → M) (B₁ : J → N) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C := G ⊗ₖ (1:P)
    let T := ginibreShiftedBlockPerturbation s t d
      (fun i ↦ c • ((A₁ i ⊗ₖ B₀)+(A₀ ⊗ₖ B₁ i)))
    (C⁻¹*T).trace=G⁻¹ (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0)*c*
      ((∑ i, (A₁ i).trace)*B₀.trace+A₀.trace*(∑ i, (B₁ i).trace)) := by
  intro G C T
  unfold T
  rw [trace_ginibreFlatShiftedBlockPerturbation a hA]
  simp only [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_kronecker,smul_eq_mul,
    ← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,mul_assoc,G]

theorem ginibreAffineMatrixControl_tensor_entry {r C D : ℝ} {A A₀ A₁ : M} {B B₀ B₁ : N}
    (hA : GinibreAffineMatrixControl r C A A₀ A₁) (hB : GinibreAffineMatrixControl r D B B₀ B₁)
    (hr : 0≤r) (h₁ : r≤1) (c : ℂ) (i j : F × H) :
    let T : P := c • (A ⊗ₖ B)
    let T₀ : P := c • (A₀ ⊗ₖ B₀)
    let T₁ : P := c • (A₁ ⊗ₖ B₀+A₀ ⊗ₖ B₁)
    let K := ‖c‖*(2*C*‖B₀‖+2*‖A₀‖*D+4*C*D)
    ‖(T-T₀) i j‖≤K*r ∧ ‖(T-T₀-T₁) i j‖≤K*r^2 := by
  intro T T₀ T₁ K
  let x := A i.1 j.1
  let x₀ := A₀ i.1 j.1
  let x₁ := A₁ i.1 j.1
  let y := B i.2 j.2
  let y₀ := B₀ i.2 j.2
  let y₁ := B₁ i.2 j.2
  have hC := hA.constant_nonneg
  have hD := hB.constant_nonneg
  have hx : ‖x-x₀‖≤2*C*r :=
    (norm_entry_le_ginibreL2OperatorNorm (A-A₀) i.1 j.1).trans (hA.norm_deviation_le hr h₁)
  have hy : ‖y-y₀‖≤2*D*r :=
    (norm_entry_le_ginibreL2OperatorNorm (B-B₀) i.2 j.2).trans (hB.norm_deviation_le hr h₁)
  have hx₀ : ‖x₀‖≤‖A₀‖ := norm_entry_le_ginibreL2OperatorNorm A₀ _ _
  have hy₀ : ‖y₀‖≤‖B₀‖ := norm_entry_le_ginibreL2OperatorNorm B₀ _ _
  have hx₁ : ‖x-x₀-x₁‖≤C*r^2 :=
    (norm_entry_le_ginibreL2OperatorNorm (A-A₀-A₁) i.1 j.1).trans hA.norm_remainder_le
  have hy₁ : ‖y-y₀-y₁‖≤D*r^2 :=
    (norm_entry_le_ginibreL2OperatorNorm (B-B₀-B₁) i.2 j.2).trans hB.norm_remainder_le
  have hp : r^2≤r := by nlinarith only [mul_nonneg hr (sub_nonneg.2 h₁)]
  change ‖c*(x*y)-c*(x₀*y₀)‖≤K*r ∧ ‖c*(x*y)-c*(x₀*y₀)-c*(x₁*y₀+x₀*y₁)‖≤K*r^2
  constructor
  · rw [show c*(x*y)-c*(x₀*y₀)=c*((x-x₀)*y₀+x₀*(y-y₀)+(x-x₀)*(y-y₀)) by ring,norm_mul]
    have hRaw : ‖(x-x₀)*y₀+x₀*(y-y₀)+(x-x₀)*(y-y₀)‖≤
        (2*C*r)*‖B₀‖+‖A₀‖*(2*D*r)+(2*C*r)*(2*D*r) := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul]; gcongr)
      · rw [norm_mul]
        gcongr
    apply (mul_le_mul_of_nonneg_left hRaw (norm_nonneg c)).trans
    unfold K
    have hQ := mul_le_mul_of_nonneg_left hp (show 0≤‖c‖*(4*C*D) by positivity)
    nlinarith only [hQ,mul_nonneg (norm_nonneg c) (mul_nonneg hC (mul_nonneg (norm_nonneg B₀) hr)),
      mul_nonneg (norm_nonneg c) (mul_nonneg (norm_nonneg A₀) (mul_nonneg hD hr))]
  · rw [show c*(x*y)-c*(x₀*y₀)-c*(x₁*y₀+x₀*y₁)=
      c*((x-x₀-x₁)*y₀+x₀*(y-y₀-y₁)+(x-x₀)*(y-y₀)) by ring,norm_mul]
    have hRaw : ‖(x-x₀-x₁)*y₀+x₀*(y-y₀-y₁)+(x-x₀)*(y-y₀)‖≤
        (C*r^2)*‖B₀‖+‖A₀‖*(D*r^2)+(2*C*r)*(2*D*r) := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul]; gcongr)
      · rw [norm_mul]
        gcongr
    apply (mul_le_mul_of_nonneg_left hRaw (norm_nonneg c)).trans
    unfold K
    nlinarith only [mul_nonneg (norm_nonneg c) (mul_nonneg hC (mul_nonneg (norm_nonneg B₀) (sq_nonneg r))),
      mul_nonneg (norm_nonneg c) (mul_nonneg (norm_nonneg A₀) (mul_nonneg hD (sq_nonneg r)))]

end NHBandPoisson
