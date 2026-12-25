module

public import NHBandPoisson.GinibreRingDeterminantTerms
public import NHBandPoisson.CrossoverBulkQuadraticTraceLag

/-! The centered Wishart radial enters linearly in the site block.
This isolates its pure and mixed contributions to the quadratic trace. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "I" => (J⊕J)×(F×F)
local notation "B" => Matrix I I ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

def crossoverBulkRadialLinearPatch (D : J→M) : B :=
  ginibreShiftedBlockPerturbation true true 0 (fun i ↦ (1:M) ⊗ₖ D i)

theorem crossoverEdgeTraceLogCoefficient_add_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L Q D : Matrix ι ι ℂ) :
    crossoverEdgeTraceLogCoefficient G (L+D) Q=crossoverEdgeTraceLogCoefficient G L Q-
      ((G⁻¹*D)^2).trace/2-((G⁻¹*D)*(G⁻¹*L)).trace := by
  simp only [crossoverEdgeTraceLogCoefficient,Matrix.mul_add,pow_two,Matrix.add_mul,Matrix.trace_add]
  rw [Matrix.trace_mul_comm (G⁻¹*L) (G⁻¹*D)]
  ring

private theorem ginibreShiftedBlockPerturbation_add_radial (R D : J→M) :
    ginibreShiftedBlockPerturbation true true 0 (fun i ↦ (1:M) ⊗ₖ (R i+D i)) =
      ginibreShiftedBlockPerturbation true true 0 (fun i ↦ (1:M) ⊗ₖ R i)+crossoverBulkRadialLinearPatch D := by
  simp only [crossoverBulkRadialLinearPatch,ginibreShiftedBlockPerturbation,Matrix.kronecker_add,
    Finset.sum_add_distrib]

set_option maxHeartbeats 7200000 in
theorem ginibreRingScalarDeterminantTerms_sum_linear_add_radial
    (a : ℂ) (R R₁ D V V₁ : J→M) (A L : J→Block) :
    let T₀ := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A L
    let T := ginibreRingScalarDeterminantTerms a R (fun i ↦ R₁ i+D i) V V₁ A L
    (∑ j,(T j).linear)=(∑ j,(T₀ j).linear)+crossoverBulkRadialLinearPatch D := by
  intro T₀ T
  have h (j : Fin 9) : (T j).linear=(T₀ j).linear+(if j=0 then crossoverBulkRadialLinearPatch D else 0) := by
    fin_cases j
    · change ginibreShiftedBlockPerturbation true true 0 (fun i ↦
        (1:ℂ) • ((0:M) ⊗ₖ (((1-‖a‖^2:ℝ):ℂ) • (1:M))+(1:M) ⊗ₖ (R₁ i+D i)))=
        ginibreShiftedBlockPerturbation true true 0 (fun i ↦
          (1:ℂ) • ((0:M) ⊗ₖ (((1-‖a‖^2:ℝ):ℂ) • (1:M))+(1:M) ⊗ₖ R₁ i))+
          (if (0:Fin 9)=0 then crossoverBulkRadialLinearPatch D else 0)
      simpa only [Matrix.zero_kronecker,zero_add,one_smul,ite_true] using
        ginibreShiftedBlockPerturbation_add_radial R₁ D
    all_goals
    rw [ite_eq_right (by decide),add_zero]
    rfl
  simp_rw [h,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

set_option maxHeartbeats 8500000 in
theorem ginibreRingScalarDeterminantTerms_sum_quadratic_add_radial
    (a : ℂ) (R R₁ D V V₁ : J→M) (A L : J→Block) (Q P₂ : Fin 9→J→M) :
    let T₀ := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A L
    let T := ginibreRingScalarDeterminantTerms a R (fun i ↦ R₁ i+D i) V V₁ A L
    (∑ j,(T j).quadratic (Q j) (P₂ j))=(∑ j,(T₀ j).quadratic (Q j) (P₂ j)) := by
  intro T₀ T
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j
  · have h (i : J) : (T 0).quadraticTensor (Q 0) (P₂ 0) i=(T₀ 0).quadraticTensor (Q 0) (P₂ 0) i := by
      change (1:ℂ) • ((1:M) ⊗ₖ P₂ 0 i+(0:M) ⊗ₖ (R₁ i+D i)+
        Q 0 i ⊗ₖ (((1-‖a‖^2:ℝ):ℂ) • (1:M)))=
        (1:ℂ) • ((1:M) ⊗ₖ P₂ 0 i+(0:M) ⊗ₖ R₁ i+Q 0 i ⊗ₖ (((1-‖a‖^2:ℝ):ℂ) • (1:M)))
      simp only [Matrix.zero_kronecker]
    exact congrArg (ginibreShiftedBlockPerturbation true true (0:J)) (funext h)
  all_goals rfl

theorem crossoverEdgeTraceLogCoefficient_ginibreRingScalarDeterminantTerms_add_radial
    (a : ℂ) (R R₁ D V V₁ : J→M) (A L : J→Block) (Q P₂ : Fin 9→J→M) :
    let T₀ := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A L
    let T := ginibreRingScalarDeterminantTerms a R (fun i ↦ R₁ i+D i) V V₁ A L
    let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    let X := ∑ j,(T₀ j).linear
    let Y := ∑ j,(T₀ j).quadratic (Q j) (P₂ j)
    let Z := crossoverBulkRadialLinearPatch D
    crossoverEdgeTraceLogCoefficient G (∑ j,(T j).linear) (∑ j,(T j).quadratic (Q j) (P₂ j))=
      crossoverEdgeTraceLogCoefficient G X Y-((G⁻¹*Z)^2).trace/2-((G⁻¹*Z)*(G⁻¹*X)).trace := by
  intro T₀ T G X Y Z
  rw [ginibreRingScalarDeterminantTerms_sum_linear_add_radial a R R₁ D V V₁ A L,
    ginibreRingScalarDeterminantTerms_sum_quadratic_add_radial a R R₁ D V V₁ A L]
  exact crossoverEdgeTraceLogCoefficient_add_linear G X Y Z

theorem trace_sq_crossoverBulkRadialLinearPatch (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (D : J→M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    ((G⁻¹*crossoverBulkRadialLinearPatch D)^2).trace =
      (k:ℂ)*∑ j : J,crossoverRankOneRegularTraceLagCoefficient l a 0 0 j*∑ i,(D i*D (i+j)).trace := by
  intro G
  rw [pow_two,crossoverBulkRadialLinearPatch,
    trace_mul_ginibreFlatShiftedBlockPerturbation_mul a hA true true true true 0 0]
  have h (i j : J) : (((1:M) ⊗ₖ D i)*((1:M) ⊗ₖ D (i+j))).trace=
      (k:ℂ)*(D i*D (i+j)).trace := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,Matrix.trace_one,Fintype.card_fin]
  simp_rw [h,← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ginibreFlatQuadraticLagCoefficient a true true true true 0 0 j*
      ((k:ℂ)*∑ i,(D i*D (i+j)).trace)=(k:ℂ)*
      (ginibreFlatQuadraticLagCoefficient a true true true true 0 0 j*∑ i,(D i*D (i+j)).trace)
  ring

end NHBandPoisson
