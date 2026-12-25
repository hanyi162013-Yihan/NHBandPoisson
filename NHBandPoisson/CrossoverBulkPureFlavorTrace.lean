module

public import NHBandPoisson.CrossoverBulkFlavorTraceSplit

/-! Trace-log contractions for the contribution supported on one
tensor factor. The flat factor contributes its rank and scalar weights. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Kronecker

namespace NHBandPoisson

variable {l : ℕ} {F H C : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] [Fintype C]
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix H H ℂ
local notation "P" => Matrix (F×H) (F×H) ℂ
local notation "Term" => GinibreShiftedTensorTerm l F H

theorem crossoverEdgeTraceLogCoefficient_rightTensorTerms (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (T : C→Term) (Q : C→J→N)
    (b : C→ℂ) (hb : ∀ c,(T c).flatLeft=b c • (1:M)) :
    let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
    let G := G₀ ⊗ₖ (1:P)
    let K (c : C) := G₀⁻¹ (ginibreSiteEdgeLabel (T c).colSite (T c).offset)
      (ginibreSiteEdgeLabel (T c).rowSite 0)
    let W (c : C) := (T c).scalar*b c
    let V (c d : C) (j : J) := ginibreFlatQuadraticLagCoefficient a
      (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset j
    crossoverEdgeTraceLogCoefficient G (∑ c,(T c).embed (T c).rightLinearTensor)
      (∑ c,(T c).embed ((T c).rightQuadraticTensor (Q c)))=
      (∑ c,K c*((Fintype.card F:ℂ)*W c*(∑ i,(Q c i).trace))) -
      (∑ c,∑ d,∑ j : J,V c d j*((Fintype.card F:ℂ)*W c*W d*
        (∑ i,((T c).linearRight i*(T d).linearRight (i+j)).trace)))/2 := by
  intro G₀ G K W V
  unfold crossoverEdgeTraceLogCoefficient
  have hQ (c : C) (i : J) : ((T c).rightQuadraticTensor (Q c) i).trace=
      (Fintype.card F:ℂ)*W c*(Q c i).trace := by
    simp only [GinibreShiftedTensorTerm.rightQuadraticTensor,hb,Matrix.trace_smul,Matrix.trace_kronecker,
      Matrix.trace_one,smul_eq_mul,W]
    ring
  have hL (c d : C) (i j : J) :
      ((T c).rightLinearTensor i*(T d).rightLinearTensor (i+j)).trace=
        (Fintype.card F:ℂ)*W c*W d*((T c).linearRight i*(T d).linearRight (i+j)).trace := by
    simp only [GinibreShiftedTensorTerm.rightLinearTensor,hb,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.mul_one,Matrix.trace_one,
      smul_eq_mul,W]
    ring
  congr 1
  · rw [Matrix.mul_sum,Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro c _
    have h : (G⁻¹*(T c).embed ((T c).rightQuadraticTensor (Q c))).trace=
        K c*∑ i,((T c).rightQuadraticTensor (Q c) i).trace :=
      trace_ginibreFlatShiftedBlockPerturbation a hA (T c).rowSite (T c).colSite (T c).offset
        ((T c).rightQuadraticTensor (Q c))
    rw [h]
    simp only [hQ,← Finset.mul_sum,K]
  · rw [pow_two]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
    rw [Finset.sum_comm]
    apply congrArg (·/2)
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have h : ((G⁻¹*(T c).embed (T c).rightLinearTensor)*(G⁻¹*(T d).embed (T d).rightLinearTensor)).trace=
        ∑ j : J,V c d j*∑ i,((T c).rightLinearTensor i*(T d).rightLinearTensor (i+j)).trace :=
      trace_mul_ginibreFlatShiftedBlockPerturbation_mul a hA
        (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset
        (T c).rightLinearTensor (T d).rightLinearTensor
    rw [h]
    simp only [hL,← Finset.mul_sum]

theorem crossoverEdgeTraceLogCoefficient_leftTensorTerms (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (T : C→Term) (Q : C→J→M)
    (b : C→ℂ) (hb : ∀ c,(T c).flatRight=b c • (1:N)) :
    let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
    let G := G₀ ⊗ₖ (1:P)
    let K (c : C) := G₀⁻¹ (ginibreSiteEdgeLabel (T c).colSite (T c).offset)
      (ginibreSiteEdgeLabel (T c).rowSite 0)
    let W (c : C) := (T c).scalar*b c
    let V (c d : C) (j : J) := ginibreFlatQuadraticLagCoefficient a
      (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset j
    crossoverEdgeTraceLogCoefficient G (∑ c,(T c).embed (T c).leftLinearTensor)
      (∑ c,(T c).embed ((T c).leftQuadraticTensor (Q c)))=
      (∑ c,K c*((Fintype.card H:ℂ)*W c*(∑ i,(Q c i).trace))) -
      (∑ c,∑ d,∑ j : J,V c d j*((Fintype.card H:ℂ)*W c*W d*
        (∑ i,((T c).linearLeft i*(T d).linearLeft (i+j)).trace)))/2 := by
  intro G₀ G K W V
  unfold crossoverEdgeTraceLogCoefficient
  have hQ (c : C) (i : J) : ((T c).leftQuadraticTensor (Q c) i).trace=
      (Fintype.card H:ℂ)*W c*(Q c i).trace := by
    simp only [GinibreShiftedTensorTerm.leftQuadraticTensor,hb,Matrix.trace_smul,Matrix.trace_kronecker,
      Matrix.trace_one,smul_eq_mul,W]
    ring
  have hL (c d : C) (i j : J) :
      ((T c).leftLinearTensor i*(T d).leftLinearTensor (i+j)).trace=
        (Fintype.card H:ℂ)*W c*W d*((T c).linearLeft i*(T d).linearLeft (i+j)).trace := by
    simp only [GinibreShiftedTensorTerm.leftLinearTensor,hb,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.mul_one,Matrix.trace_one,
      smul_eq_mul,W]
    ring
  congr 1
  · rw [Matrix.mul_sum,Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro c _
    have h : (G⁻¹*(T c).embed ((T c).leftQuadraticTensor (Q c))).trace=
        K c*∑ i,((T c).leftQuadraticTensor (Q c) i).trace :=
      trace_ginibreFlatShiftedBlockPerturbation a hA (T c).rowSite (T c).colSite (T c).offset
        ((T c).leftQuadraticTensor (Q c))
    rw [h]
    simp only [hQ,← Finset.mul_sum,K]
  · rw [pow_two]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
    rw [Finset.sum_comm]
    apply congrArg (·/2)
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have h : ((G⁻¹*(T c).embed (T c).leftLinearTensor)*(G⁻¹*(T d).embed (T d).leftLinearTensor)).trace=
        ∑ j : J,V c d j*∑ i,((T c).leftLinearTensor i*(T d).leftLinearTensor (i+j)).trace :=
      trace_mul_ginibreFlatShiftedBlockPerturbation_mul a hA
        (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset
        (T c).leftLinearTensor (T d).leftLinearTensor
    rw [h]
    simp only [hL,← Finset.mul_sum]

end NHBandPoisson
