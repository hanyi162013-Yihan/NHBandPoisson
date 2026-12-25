module

public import NHBandPoisson.CrossoverBulkRadialTraceSplit

/-! A mixed radial trace is a lag-weighted pairing between a Wishart
site matrix and the partial trace of the other linear stencil. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

def crossoverFlavorPartialTrace (B : P) : M :=
  fun s t ↦ ∑ c : F,B (c,s) (c,t)

theorem trace_kronecker_one_mul_eq_crossoverFlavorPartialTrace (D : M) (B : P) :
    (((1:M) ⊗ₖ D)*B).trace=(D*crossoverFlavorPartialTrace B).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,crossoverFlavorPartialTrace,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

set_option maxHeartbeats 5000000 in
theorem trace_crossoverBulkRadialLinearPatch_mul_scalar_linear
    (a : ℂ) (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R R₁ V V₁ D : J→M) (A L : J→Block) :
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A L
    let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    ((G⁻¹*crossoverBulkRadialLinearPatch D)*(G⁻¹*(∑ c,(T c).linear))).trace =
      ∑ c,∑ j : J,crossoverRankOneRegularTraceLagCoefficient l a 0 c j*
        ∑ i : J,(D i*crossoverFlavorPartialTrace ((T c).linearTensor (i+j))).trace := by
  intro T G
  rw [Matrix.mul_sum,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro c _
  change ((G⁻¹*ginibreShiftedBlockPerturbation true true 0 (fun i ↦ (1:M) ⊗ₖ D i))*
    (G⁻¹*ginibreShiftedBlockPerturbation (T c).rowSite (T c).colSite (T c).offset (T c).linearTensor)).trace=_
  rw [trace_mul_ginibreFlatShiftedBlockPerturbation_mul a hG true true
    (T c).rowSite (T c).colSite 0 (T c).offset]
  have hCoeff (j : J) :
      ginibreFlatQuadraticLagCoefficient a true true (T c).rowSite (T c).colSite 0 (T c).offset j=
        crossoverRankOneRegularTraceLagCoefficient l a 0 c j :=
    ginibreFlatQuadraticLagCoefficient_eq_rankOneTemplate a R R₁ V V₁ A L 0 c j
  simp only [hCoeff,trace_kronecker_one_mul_eq_crossoverFlavorPartialTrace]

end NHBandPoisson
