module

public import NHBandPoisson.CrossoverCenterAngularEdgeTrace

/-! In the center, each mixed spatial-angular contraction factors
into the two scalar traces at their respective increment sites. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ

theorem trace_ginibreCenterInverse_mul_mixedEdge (d : J) (X Z : J→M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    (K⁻¹*ginibreShiftedBlockPerturbation false false d (fun i ↦ X i ⊗ₖ Z i)).trace =
      G⁻¹ (.inr d) (.inr 0)*∑ i : J,(X i).trace*(Z i).trace := by
  intro G K
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  rw [trace_ginibreFlatShiftedBlockPerturbation 0 hG]
  simp only [ginibreSiteEdgeLabel,Bool.false_eq_true,ite_false,Matrix.trace_kronecker]
  rfl

def crossoverCenterMixedEdgeLag (d h : J) : ℂ :=
  (2/9)*crossoverFlatBlockQuadraticLagCoefficient 0 false false false false d 0 h+
  (1/9)*crossoverFlatBlockQuadraticLagCoefficient 0 false false false false d 1 h

set_option maxHeartbeats 5900000 in
theorem trace_ginibreCenterInverse_mul_spatialAngularEdge_pair (d : J) (X Z : J→M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    ((K⁻¹*ginibreShiftedBlockPerturbation false false d (fun i ↦ X i ⊗ₖ (1:M)))*
      (K⁻¹*crossoverCenterAngularEdgePerturbation Z)).trace =
      ∑ h : J,crossoverCenterMixedEdgeLag d h*∑ i : J,(X i).trace*(Z (i+h)).trace := by
  intro G K
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  unfold crossoverCenterAngularEdgePerturbation
  rw [Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,
    trace_ginibreFlatInverse_shiftedBlock_pair 0 hG,trace_ginibreFlatInverse_shiftedBlock_pair 0 hG]
  simp only [Matrix.mul_smul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.trace_smul,Matrix.trace_kronecker,smul_eq_mul,crossoverCenterMixedEdgeLag]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [← Finset.mul_sum]
  ring

theorem exists_crossoverCenterMixedEdgeLag_geometric :
    ∃ C q : ℝ, 0<C ∧ 0<q ∧ q<1 ∧ ∀ l : ℕ,3≤l+1 → ∀ d h : Fin (l+1),
      ‖crossoverCenterMixedEdgeLag d h‖≤C*q^(cyclicBlockDistance h 0) := by
  obtain ⟨C,q,hC,hq,hq₁,H⟩ :=
    exists_crossoverFlatBlockQuadraticLagCoefficient_geometric (by norm_num : (0:ℝ)<1)
  refine ⟨C,q,hC,hq,hq₁,?_⟩
  intro l hl d h
  have H₀ := H l hl 0 (by simp) false false false false d 0 h (.inl rfl)
  have H₁ := H l hl 0 (by simp) false false false false d 1 h (.inr (.inl rfl))
  unfold crossoverCenterMixedEdgeLag
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_div]
  norm_num
  have hB : 0≤C*q^(cyclicBlockDistance h 0) := by positivity
  linarith only [H₀,H₁,hB]

end NHBandPoisson
