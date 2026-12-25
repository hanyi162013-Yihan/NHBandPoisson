module

public import NHBandPoisson.GinibrePeriodicSparseNorm
public import NHBandPoisson.GinibreExtensiveDeterminantBound

/-! Local Taylor errors on a finite-width ring give an extensive log determinant
error with a coefficient independent of the number of sites. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
variable {L : ℕ} [NeZero L]
local notation "I" => (Fin L × J)
local notation "M" => Matrix I I ℂ

omit [DecidableEq J] [Nonempty J] in
theorem sum_norm_ginibrePeriodicBand_le (N : M) (r : ℕ)
    (hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) r N)
    (e : Fin L → ℝ) (he : ∀ i, 0≤e i) (h : ∀ i j, ‖N i j‖≤e i.1) :
    (∑ j, ∑ i, ‖N i j‖)≤(2*(r:ℝ)+1)*(Fintype.card J:ℝ)^2*(∑ i, e i) := by
  rw [Finset.sum_comm]
  have hR (i : I) : (∑ j, ‖N i j‖)≤(2*(r:ℝ)+1)*(Fintype.card J:ℝ)*e i.1 :=
    sum_ginibrePeriodicBandWeights_le i.1 r (fun j ↦ ‖N i j‖) (he i.1) (h i)
      (fun j hh ↦ by rw [hBand i j hh,norm_zero])
  calc
    _ ≤ ∑ i : I, (2*(r:ℝ)+1)*(Fintype.card J:ℝ)*e i.1 := Finset.sum_le_sum fun i _ ↦ hR i
    _ = _ := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp_rw [show ∀ i : Fin L,
        (Fintype.card J:ℝ)*((2*(r:ℝ)+1)*(Fintype.card J:ℝ)*e i)=
          ((2*(r:ℝ)+1)*(Fintype.card J:ℝ)^2)*e i by intro i; ring,← Finset.mul_sum]

omit [DecidableEq J] [Nonempty J] in
theorem ginibreComplexFrobeniusSq_periodicBand_le (N : M) (r : ℕ)
    (hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) r N)
    (e : Fin L → ℝ) (h : ∀ i j, ‖N i j‖≤e i.1) :
    ginibreComplexFrobeniusSq N≤(2*(r:ℝ)+1)*(Fintype.card J:ℝ)^2*(∑ i, (e i)^2) := by
  unfold ginibreComplexFrobeniusSq
  rw [Finset.sum_comm]
  have hR (i : I) : (∑ j, ‖N i j‖^2)≤(2*(r:ℝ)+1)*(Fintype.card J:ℝ)*(e i.1)^2 :=
    sum_ginibrePeriodicBandWeights_le i.1 r (fun j ↦ ‖N i j‖^2) (sq_nonneg _)
      (fun j ↦ pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)
      (fun j hh ↦ by rw [hBand i j hh]; simp)
  calc
    _ ≤ ∑ i : I, (2*(r:ℝ)+1)*(Fintype.card J:ℝ)*(e i.1)^2 := Finset.sum_le_sum fun i _ ↦ hR i
    _ = _ := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp_rw [show ∀ i : Fin L,
        (Fintype.card J:ℝ)*((2*(r:ℝ)+1)*(Fintype.card J:ℝ)*(e i)^2)=
          ((2*(r:ℝ)+1)*(Fintype.card J:ℝ)^2)*(e i)^2 by intro i; ring,← Finset.mul_sum]

set_option maxHeartbeats 2500000 in
theorem exists_ginibrePeriodicLogDetExpansion (A B R : M) (hA : IsUnit A.det) (r : ℕ)
    (hB : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) r (B+R))
    (hR : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) r R)
    (e f : Fin L → ℝ) (hf : ∀ i, 0≤f i)
    (he : ∀ i j, ‖(B+R) i j‖≤e i.1) (hRem : ∀ i j, ‖R i j‖≤f i.1)
    {d K : ℝ} (hd : 0≤d) (hMax : ∀ i, e i≤d) (hK : ‖A⁻¹‖≤K)
    (hSmall : K*((2*(r:ℝ)+1)*(Fintype.card J:ℝ)*d)≤1/2) :
    ∃ z : ℂ, (A+B+R).det=A.det*Complex.exp z ∧
      ‖z-(A⁻¹*B).trace‖≤(2*(r:ℝ)+1)*(Fintype.card J:ℝ)^2*
        (K*(∑ i, f i)+2*K^2*(∑ i, (e i)^2)) := by
  have hNorm := l2_norm_ginibrePeriodicBand_le (B+R) hB hd (fun i j ↦ (he i j).trans (hMax i.1))
  have hS := (norm_mul_le A⁻¹ (B+R)).trans ((mul_le_mul hK hNorm (norm_nonneg _)
    ((norm_nonneg _).trans hK)).trans hSmall)
  obtain ⟨z,heq,hz⟩ := exists_ginibreExtensiveDeterminantPerturbation A B R hA hS
  refine ⟨z,heq,hz.trans ?_⟩
  have hEntry := sum_norm_ginibrePeriodicBand_le R r hR f hf hRem
  have hFrob := ginibreComplexFrobeniusSq_periodicBand_le (B+R) r hB e he
  have hT := ginibreComplexFrobeniusSq_nonneg (B+R)
  have hK₀ : 0≤K := (norm_nonneg _).trans hK

  have hE : 0≤∑ j, ∑ i, ‖R i j‖ := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  calc
    _ ≤ K*((2*(r:ℝ)+1)*(Fintype.card J:ℝ)^2*(∑ i, f i))+
        2*K^2*((2*(r:ℝ)+1)*(Fintype.card J:ℝ)^2*(∑ i, (e i)^2)) := by
      gcongr
    _ = _ := by ring

end NHBandPoisson
