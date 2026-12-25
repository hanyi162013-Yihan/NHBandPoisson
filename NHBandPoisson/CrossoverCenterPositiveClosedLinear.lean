module

public import NHBandPoisson.CrossoverCenterPositiveMatrixJet
public import NHBandPoisson.CrossoverCenterMixedTrace

/-! The first positive trace of the center edge is zero on a closed
first-order spatial increment array in every rank. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "P" => Matrix (Fin k×Fin k) (Fin k×Fin k) ℂ
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverCenterSpatialEdgePerturbation (A B C D : J→M) :
    Matrix ((J⊕J)×(Fin k×Fin k)) ((J⊕J)×(Fin k×Fin k)) ℂ :=
  ginibreShiftedBlockPerturbation false false 0 (fun i ↦ (A (next i)+D i) ⊗ₖ (1:M))+
  ginibreShiftedBlockPerturbation false false 1 (fun i ↦ B (next i) ⊗ₖ (1:M))+
  ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ C i ⊗ₖ (1:M))

set_option maxHeartbeats 5200000 in
theorem trace_ginibreCenterInverse_mul_spatialEdge (A B C D : J→M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    (K⁻¹*crossoverCenterSpatialEdgePerturbation A B C D).trace =
      (k:ℂ)*(G⁻¹ (.inr 0) (.inr 0)*((∑ i : J,(A i).trace)+(∑ i : J,(D i).trace))+
        G⁻¹ (.inr 1) (.inr 0)*(∑ i : J,(B i).trace)+G⁻¹ (.inr (-1)) (.inr 0)*(∑ i : J,(C i).trace)) := by
  intro G K
  unfold crossoverCenterSpatialEdgePerturbation
  rw [Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,
    trace_ginibreCenterInverse_mul_mixedEdge 0 (fun i ↦ A (next i)+D i) (fun _ ↦ (1:M)),
    trace_ginibreCenterInverse_mul_mixedEdge 1 (fun i ↦ B (next i)) (fun _ ↦ (1:M)),
    trace_ginibreCenterInverse_mul_mixedEdge (-1) C (fun _ ↦ (1:M))]
  simp only [Matrix.trace_one,Fintype.card_fin,← Finset.sum_mul,Matrix.trace_add,
    Finset.sum_add_distrib,Equiv.sum_comp next (fun i ↦ (A i).trace),Equiv.sum_comp next (fun i ↦ (B i).trace)]
  ring

/-- The first positive site-edge perturbation from a forward tangent
array, with the backward neighbor given by the negative preceding tangent. -/
def crossoverCenterPositiveMatrixLinear (X : J→M) :
    Matrix ((J⊕J)×(Fin k×Fin k)) ((J⊕J)×(Fin k×Fin k)) ℂ :=
  let B (i : J) := -X (prev i)
  let H (i : J) := X i+(X i)ᴴ
  let N (i : J) := -(1/3:ℂ) • (B i+(B i)ᴴ+H i)
  crossoverCenterSpatialEdgePerturbation
    (fun i ↦ -(1/9:ℂ) • ((B i)ᴴ+N i+B i))
    (fun i ↦ (1/9:ℂ) • ((B i)ᴴ+N i+H i))
    (fun i ↦ (1/9:ℂ) • (H i+N i+B i))
    (fun i ↦ (1/3:ℂ) • H i-(1/9:ℂ) • (H i+N i+H i))

set_option maxHeartbeats 6500000 in
theorem trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_sum_trace_zero
    (X : J→M) (hX : (∑ i : J,(X i).trace)=0) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    (K⁻¹*crossoverCenterPositiveMatrixLinear X).trace=0 := by
  intro G K
  let B (i : J) := -X (prev i)
  let H (i : J) := X i+(X i)ᴴ
  let N (i : J) := -(1/3:ℂ) • (B i+(B i)ᴴ+H i)
  have hAdj (Z : J→M) (hZ : (∑ i : J,(Z i).trace)=0) : (∑ i : J,((Z i)ᴴ).trace)=0 := by
    simp only [Matrix.trace_conjTranspose]
    change (∑ i : J, (starRingEnd ℂ) ((Z i).trace))=0
    rw [← map_sum,hZ,map_zero]
  have hH : (∑ i : J,(H i).trace)=0 := by simp only [H,Matrix.trace_add,Finset.sum_add_distrib,hX,hAdj X hX,add_zero]
  have hB : (∑ i : J,(B i).trace)=0 := by
    simp only [B,Matrix.trace_neg,Finset.sum_neg_distrib,Equiv.sum_comp prev (fun i ↦ (X i).trace),hX,neg_zero]
  have hN : (∑ i : J,(N i).trace)=0 := by
    simp only [N,Matrix.trace_smul,smul_eq_mul,← Finset.mul_sum,Matrix.trace_add,
      Finset.sum_add_distrib,hB,hAdj B hB,hH,add_zero,mul_zero]
  change (K⁻¹*crossoverCenterSpatialEdgePerturbation
    (fun i ↦ -(1/9:ℂ) • ((B i)ᴴ+N i+B i)) (fun i ↦ (1/9:ℂ) • ((B i)ᴴ+N i+H i))
    (fun i ↦ (1/9:ℂ) • (H i+N i+B i)) (fun i ↦ (1/3:ℂ) • H i-(1/9:ℂ) • (H i+N i+H i))).trace=0
  rw [trace_ginibreCenterInverse_mul_spatialEdge]
  simp only [Matrix.trace_smul,smul_eq_mul,Matrix.trace_add,Matrix.trace_sub,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_add_distrib,hAdj B hB,hB,hH,hN,add_zero,sub_zero,mul_zero]

end NHBandPoisson
