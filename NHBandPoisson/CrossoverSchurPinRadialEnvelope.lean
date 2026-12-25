module

public import NHBandPoisson.CrossoverSchurPinFlavorEnergy
public import NHBandPoisson.CrossoverSchurPinFloorTrace
public import NHBandPoisson.GinibreSpecialFlavorCompression

/-! The off-diagonal floor mass is bounded by the trace-weighted
radial excess. The angular unitary factors cost nothing. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "T" => Fin (k*l)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ

def crossoverSchurPinSiteWeight (U : Matrix I T ℂ) (i : J) :=
  (Uᴴ*ginibreRingAmplitudeBlock i*U).trace.re

theorem crossoverSchurPin_frame_weights (hL : 3≤l+1) (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (hU : Uᴴ*U=1)
    (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let A (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
    let B (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
    (∀ i, (A i).PosSemidef) ∧ (∑ i, A i)=1 ∧ (∀ i, (B i).PosSemidef) ∧ ((1:Matrix T T ℂ)-∑ i, B i).PosSemidef := by
  intro A B
  have hE (i : J) : (ginibreRingAmplitudeBlock (k:=k) i).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro p
    change 0 ≤ (if p.1=i then (1:ℂ) else 0)
    split_ifs <;> simp
  have hΛ (i : J) : (ginibreRingAmplitudeActive (k:=k) i).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro p
    change 0 ≤ (if Adjacent i p.1 then (1/3:ℂ) else 0)
    split_ifs <;> norm_num [Complex.nonneg_iff]
  have hSum : (∑ i : J, ginibreRingAmplitudeBlock (k:=k) i) = 1 := by
    ext p q
    by_cases h : p=q
    · subst q; simp [ginibreRingAmplitudeBlock,Matrix.sum_apply]
    · simp [ginibreRingAmplitudeBlock,Matrix.sum_apply,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have hActive : (∑ i : J, ginibreRingAmplitudeActive (k:=k) i) = 1 := by
    ext p q
    by_cases h : p=q
    · subst q
      simp only [Matrix.sum_apply,ginibreRingAmplitudeActive,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,ginibreRingOrdinaryWeight]
      simp_rw [show ∀ i : J, Adjacent i p.1 ↔ Adjacent p.1 i from fun i ↦ ⟨adjacent_symm,adjacent_symm⟩]
      rw [sum_if_adjacent_eq_neighbors hL p.1 (fun _ ↦ (1/3:ℂ))]
      norm_num
    · simp [ginibreRingAmplitudeActive,Matrix.sum_apply,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  refine ⟨fun i ↦ (hE i).conjTranspose_mul_mul_same U,?_,fun i ↦ flagComplementCovariance_posSemidef _ Q U (hΛ i) (hCov i),
    one_sub_sum_flagComplementCovariance_posSemidef _ Q U hΛ hActive hU⟩
  simp only [A,← Matrix.sum_mul,← Matrix.mul_sum,hSum,Matrix.mul_one,hU]

theorem crossoverSchurPinBlockProduct_le_radial_excess (hL : 3≤l+1) (z : F → ℂ) (A : M)
    (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (X : J → M) (Y : J → ComplexUnitary F) (hU : Uᴴ*U=1)
    (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {η : ℝ} (hCap : η^2≤Real.exp (-1)) :
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    crossoverSchurPinBlockProduct C η ≤
      Real.exp (∑ i, crossoverSchurPinSiteWeight U i*(ginibreComplexFrobeniusSq (X i)-(k:ℝ))) := by
  intro C
  let L (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
  let V (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
  obtain ⟨hL₀,hLS,hV₀,hVS⟩ := crossoverSchurPin_frame_weights hL Q U hU hCov
  change (∑ i, L i)=1 at hLS
  change ((1:Matrix T T ℂ)-∑ i, V i).PosSemidef at hVS
  have htop : C.toBlocks₁₂ = -∑ i, L i ⊗ₖ (X i*(Y i).val) := by
    ext p q
    simp only [C,crossoverSchurPinSpecialMatrix,ginibreFormalSpecialMatrix,Matrix.toBlocks_fromBlocks₁₂,
      Matrix.of_apply,RingHom.id_apply,Matrix.neg_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,L]
  have hbot : C.toBlocks₂₁ = ∑ i, V i ⊗ₖ (Y i).valᴴ := by
    ext p q
    simp only [C,crossoverSchurPinSpecialMatrix,ginibreFormalSpecialMatrix,Matrix.toBlocks_fromBlocks₂₁,
      Matrix.of_apply,RingHom.id_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,V]
  have hFU (i : J) : ginibreComplexFrobeniusSq (X i*(Y i).val) = ginibreComplexFrobeniusSq (X i) := by
    simp only [ginibreComplexFrobeniusSq_eq_trace_re,Matrix.conjTranspose_mul]
    have ha : X i*(Y i).val*((Y i).valᴴ*(X i)ᴴ)=(X i*((Y i).val*(Y i).valᴴ))*(X i)ᴴ := by simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm,ha,complexUnitary_mul_conjTranspose,Matrix.mul_one,Matrix.trace_mul_comm]
  have hFY (i : J) : ginibreComplexFrobeniusSq (Y i).valᴴ = (k:ℝ) := by
    simp [ginibreComplexFrobeniusSq_eq_trace_re,complexUnitary_mul_conjTranspose]
  have hOne : ((1:Matrix T T ℂ)-∑ i, L i).PosSemidef := by rw [hLS,sub_self]; exact Matrix.PosSemidef.zero
  have h₁ := ginibreComplexFrobeniusSq_subunital_flavor_sum L (fun i ↦ X i*(Y i).val) hL₀ hOne
  have h₂ := ginibreComplexFrobeniusSq_subunital_flavor_sum V (fun i ↦ (Y i).valᴴ) hV₀ hVS
  simp_rw [hFU] at h₁
  simp_rw [hFY] at h₂
  have hW : (∑ i, (L i).trace.re) = (k*l:ℕ) := by
    simp only [← Complex.re_sum,← Matrix.trace_sum,hLS,Matrix.trace_one,Fintype.card_fin,Complex.natCast_re]
  have hV := (Complex.nonneg_iff.mp hVS.trace_nonneg).1
  simp only [Matrix.trace_sub,Matrix.trace_one,Complex.sub_re,Complex.natCast_re,Fintype.card_fin,Matrix.trace_sum,Complex.re_sum] at hV
  apply (crossoverSchurPinBlockProduct_le_exp_trace C hCap).trans
  apply Real.exp_le_exp.mpr
  rw [htop,hbot,show ∀ B : Matrix (T×F) (T×F) ℂ, ginibreComplexFrobeniusSq (-B)=ginibreComplexFrobeniusSq B by
    intro B; simp [ginibreComplexFrobeniusSq]]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  change _ ≤ (∑ i, (L i).trace.re*ginibreComplexFrobeniusSq (X i))-(∑ i, (L i).trace.re)*(k:ℝ)
  rw [hW]
  rw [← Finset.sum_mul] at h₂
  push_cast at hV hW ⊢
  nlinarith only [h₁,h₂,mul_nonneg hV (Nat.cast_nonneg k)]

end NHBandPoisson
