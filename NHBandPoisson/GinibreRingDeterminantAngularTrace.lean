module

public import NHBandPoisson.GinibreRingDeterminantTrace
public import NHBandPoisson.GinibreFlatAngularTraceReality

/-! The three angular contributions to the linear trace combine into a
single real coefficient times the summed trace of the angular variation. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 6400000 in
theorem ginibreRingScalarDeterminantLinearTrace_sub_zeroAngle (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R R₁ V V₁ : J → M) (A B : J → Block) :
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    let T₀ := ginibreRingScalarDeterminantTerms a R R₁ V (fun _ ↦ 0) A B
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C := G ⊗ₖ (1:P)
    (C⁻¹*(∑ j, (T j).linear)).trace-(C⁻¹*(∑ j, (T₀ j).linear)).trace=
      ginibreFlatAngularTraceCoefficient l k a*(∑ i, (V₁ i).trace) := by
  intro T T₀ G C
  let c (j : Fin 9) : ℂ :=
    if j=3 then (G⁻¹ (.inl 1) (.inr 0)*(-star a))*((1/3:ℂ)*(k:ℂ))
    else if j=5 then G⁻¹ (.inr 0) (.inr 0)*((2/9:ℂ)*(k:ℂ))
    else if j=7 then G⁻¹ (.inr 1) (.inr 0)*((1/9:ℂ)*(k:ℂ))
    else 0
  let S := ∑ i, (V₁ i).trace
  have hTerm (j : Fin 9) :
      (C⁻¹*(T j).linear).trace-(C⁻¹*(T₀ j).linear).trace=c j*S := by
    have hT := (T j).trace_mul_flatInverse_linear a hA
    have hT₀ := (T₀ j).trace_mul_flatInverse_linear a hA
    rw [hT,hT₀]
    fin_cases j <;>
      simp only [T,T₀,ginibreRingScalarDeterminantTerms,ginibreSpecialFlatBlocks,c,
        Matrix.cons_val_zero,Matrix.cons_val_succ,ginibreSiteEdgeLabel,Matrix.trace_smul,
        Matrix.trace_one,Matrix.trace_zero,Matrix.trace_conjTranspose,smul_eq_mul,
        Finset.sum_const_zero,Fintype.card_fin,zero_mul,mul_zero,add_zero,sub_self,
        ↓reduceIte,star_mul,star_div,star_one,star_natCast] <;>
      try norm_num <;> try ring
  rw [Matrix.mul_sum,Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum,← Finset.sum_sub_distrib]
  simp_rw [hTerm,← Finset.sum_mul]
  have hCoef : (∑ j, c j)=ginibreFlatAngularTraceCoefficient l k a := by
    rw [sum_ginibre_finNine c]
    unfold c G ginibreFlatAngularTraceCoefficient
    norm_num
  rw [hCoef]

end NHBandPoisson
