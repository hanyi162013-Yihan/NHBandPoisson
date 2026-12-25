module

public import NHBandPoisson.CrossoverBulkQuadraticTraceLag

/-! Each scalar stencil tensor has positive, compact and mixed
quadratic contributions. Their trace-log decomposition is exact. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Kronecker

namespace NHBandPoisson

variable {l : ℕ} {F H A : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] [Fintype A]
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix H H ℂ
local notation "P" => Matrix (F×H) (F×H) ℂ
local notation "G" => Matrix ((J⊕J)×(F×H)) ((J⊕J)×(F×H)) ℂ
local notation "Term" => GinibreShiftedTensorTerm l F H

namespace GinibreShiftedTensorTerm

def leftLinearTensor (T : Term) (i : J) : P :=
  T.scalar • (T.linearLeft i ⊗ₖ T.flatRight)

def rightLinearTensor (T : Term) (i : J) : P :=
  T.scalar • (T.flatLeft ⊗ₖ T.linearRight i)

def leftQuadraticTensor (T : Term) (Q : J→M) (i : J) : P :=
  T.scalar • (Q i ⊗ₖ T.flatRight)

def rightQuadraticTensor (T : Term) (Q : J→N) (i : J) : P :=
  T.scalar • (T.flatLeft ⊗ₖ Q i)

def mixedQuadraticTensor (T : Term) (i : J) : P :=
  T.scalar • (T.linearLeft i ⊗ₖ T.linearRight i)

omit [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] in
theorem embed_add (T : Term) (X Y : J→P) :
    T.embed (fun i ↦ X i+Y i)=T.embed X+T.embed Y := by
  simp only [embed,ginibreShiftedBlockPerturbation,Matrix.kronecker_add,Finset.sum_add_distrib]

theorem linear_eq_flavor_sum (T : Term) :
    T.linear=T.embed T.leftLinearTensor+T.embed T.rightLinearTensor := by
  unfold linear
  rw [← embed_add]
  apply congrArg (fun U : J→P ↦ T.embed U)
  funext i
  exact smul_add _ _ _

theorem quadratic_eq_flavor_sum (T : Term) (L : J→M) (R : J→N) :
    T.quadratic L R=T.embed (T.leftQuadraticTensor L)+T.embed (T.rightQuadraticTensor R)+
      T.embed T.mixedQuadraticTensor := by
  unfold quadratic
  rw [← embed_add,← embed_add]
  apply congrArg (fun U : J→P ↦ T.embed U)
  funext i
  simp only [quadraticTensor,leftQuadraticTensor,rightQuadraticTensor,mixedQuadraticTensor,smul_add]
  abel

end GinibreShiftedTensorTerm

set_option maxHeartbeats 5500000 in
theorem crossoverEdgeTraceLogCoefficient_shiftedTensorTerms_flavor_split
    (G₀ : G) (T : A→Term) (L : A→J→M) (R : A→J→N) :
    let X := ∑ c,(T c).embed (T c).leftLinearTensor
    let Y := ∑ c,(T c).embed (T c).rightLinearTensor
    let Q := ∑ c,(T c).embed ((T c).leftQuadraticTensor (L c))
    let D := ∑ c,(T c).embed ((T c).rightQuadraticTensor (R c))
    let E := ∑ c,(T c).embed (T c).mixedQuadraticTensor
    crossoverEdgeTraceLogCoefficient G₀ (∑ c,(T c).linear) (∑ c,(T c).quadratic (L c) (R c))=
      crossoverEdgeTraceLogCoefficient G₀ X Q+crossoverEdgeTraceLogCoefficient G₀ Y D+
        ((G₀⁻¹*E).trace-((G₀⁻¹*X)*(G₀⁻¹*Y)).trace) := by
  intro X Y Q D E
  simp_rw [GinibreShiftedTensorTerm.linear_eq_flavor_sum,GinibreShiftedTensorTerm.quadratic_eq_flavor_sum,
    Finset.sum_add_distrib]
  change crossoverEdgeTraceLogCoefficient G₀ (X+Y) (Q+D+E)=_
  simp only [crossoverEdgeTraceLogCoefficient,pow_two,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  rw [Matrix.trace_mul_comm (G₀⁻¹*Y) (G₀⁻¹*X)]
  ring

theorem trace_shiftedTensorTerms_mixedQuadratic (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (T : A→Term) :
    let K := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
    let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    (G₀⁻¹*(∑ c,(T c).embed (T c).mixedQuadraticTensor)).trace =
      ∑ c,K (ginibreSiteEdgeLabel (T c).colSite (T c).offset) (ginibreSiteEdgeLabel (T c).rowSite 0)*
        (T c).scalar*(∑ i,((T c).linearLeft i).trace*((T c).linearRight i).trace) := by
  intro K G₀
  rw [Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [show (G₀⁻¹*(T c).embed (T c).mixedQuadraticTensor).trace=
      K (ginibreSiteEdgeLabel (T c).colSite (T c).offset) (ginibreSiteEdgeLabel (T c).rowSite 0)*
        (∑ i,((T c).mixedQuadraticTensor i).trace) from
      trace_ginibreFlatShiftedBlockPerturbation a hA (T c).rowSite (T c).colSite (T c).offset
        (T c).mixedQuadraticTensor]
  simp only [GinibreShiftedTensorTerm.mixedQuadraticTensor,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_kronecker,← Finset.mul_sum,mul_assoc]

set_option maxHeartbeats 4400000 in
theorem trace_shiftedTensorTerms_crossLinear (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (T : A→Term) :
    let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    let X := ∑ c,(T c).embed (T c).leftLinearTensor
    let Y := ∑ c,(T c).embed (T c).rightLinearTensor
    ((G₀⁻¹*X)*(G₀⁻¹*Y)).trace=
      ∑ c,∑ d,∑ j : J,ginibreFlatQuadraticLagCoefficient a
        (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset j*
        ((T c).scalar*(T d).scalar)*
        ∑ i,((T c).linearLeft i*(T d).flatLeft).trace*((T c).flatRight*(T d).linearRight (i+j)).trace := by
  intro G₀ X Y
  change ((G₀⁻¹*(∑ c,(T c).embed (T c).leftLinearTensor))*
    (G₀⁻¹*(∑ d,(T d).embed (T d).rightLinearTensor))).trace=_
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [show ((G₀⁻¹*(T c).embed (T c).leftLinearTensor)*(G₀⁻¹*(T d).embed (T d).rightLinearTensor)).trace=
      ∑ j : J,ginibreFlatQuadraticLagCoefficient a
        (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite (T c).offset (T d).offset j*
        ∑ i,((T c).leftLinearTensor i*(T d).rightLinearTensor (i+j)).trace from
      trace_mul_ginibreFlatShiftedBlockPerturbation_mul a hA (T c).rowSite (T c).colSite
        (T d).rowSite (T d).colSite (T c).offset (T d).offset (T c).leftLinearTensor (T d).rightLinearTensor]
  simp only [GinibreShiftedTensorTerm.leftLinearTensor,GinibreShiftedTensorTerm.rightLinearTensor,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Matrix.mul_kronecker_mul,Matrix.trace_smul,
    smul_eq_mul,Matrix.trace_kronecker,← Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end NHBandPoisson
