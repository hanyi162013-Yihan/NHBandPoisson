module

public import NHBandPoisson.CrossoverPhysicalTraceEstimate
public import NHBandPoisson.GinibreRingFrameSiteRows

/-! The local Gram ratio in the physical trace estimate is controlled
by the oscillation of positive frames and not by their normalization. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem sum_ginibreRingOrdinaryWeight_eq_one (hL : 3≤l+1) (i : J) :
    (∑ s,ginibreRingOrdinaryWeight i s)=1 := by
  have h := sum_if_adjacent_eq_neighbors hL i (fun _ : J ↦ (1/3:ℂ))
  simpa only [ginibreRingOrdinaryWeight,Fin.sum_univ_three] using h.trans (by norm_num)

theorem norm_ginibreRingWeightedGram_sub_le (hL : 3≤l+1) (G : J→M) (i s : J)
    {d : ℝ} (hd : 0≤d) (h : ∀ t,ginibreRingOrdinaryWeight i t≠0 → ‖G t-G s‖≤d) :
    ‖(∑ t,ginibreRingOrdinaryWeight i t • G t)-G s‖≤d := by
  have hSum : (∑ t,ginibreRingOrdinaryWeight i t • G t)-G s =
      ∑ t,ginibreRingOrdinaryWeight i t • (G t-G s) := by
    rw [show (∑ t,ginibreRingOrdinaryWeight i t • (G t-G s))=
      (∑ t,ginibreRingOrdinaryWeight i t • G t)-
        (∑ t,ginibreRingOrdinaryWeight i t • G s) by simp only [smul_sub,Finset.sum_sub_distrib],
      ← Finset.sum_smul,sum_ginibreRingOrdinaryWeight_eq_one hL i,one_smul]
  rw [hSum]
  calc
    _ ≤ ∑ t, ‖ginibreRingOrdinaryWeight i t‖*d := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      rw [norm_smul]
      by_cases h₀ : ginibreRingOrdinaryWeight i t=0
      · rw [h₀,norm_zero,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (h t h₀) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sum_norm_ginibreRingOrdinaryWeight_le i) hd

private theorem norm_gramRatio_sub_one_le
    {R : Type*} [NormedRing R] (A C G K : R) (hC : A*C=1) :
    ‖A*G*K-1‖≤‖A‖*‖G-C‖*‖K‖+‖K-1‖ := by
  have hEq : A*G*K-1=A*(G-C)*K+(K-1) := by
    rw [mul_sub,sub_mul,hC,one_mul]
    abel
  rw [hEq]
  have h : ‖A*(G-C)*K‖≤‖A‖*‖G-C‖*‖K‖ := calc
    _ ≤ ‖A*(G-C)‖*‖K‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_mul_le A (G-C)) (norm_nonneg K)
  exact (norm_add_le (A*(G-C)*K) (K-1)).trans (add_le_add h le_rfl)

theorem norm_ginibrePinnedGramRatio_sub_one_le (C G K : M) (hC : IsUnit C.det) :
    ‖C⁻¹*G*K-1‖≤‖C⁻¹‖*‖G-C‖*‖K‖+‖K-1‖ :=
  norm_gramRatio_sub_one_le C⁻¹ C G K (Matrix.nonsing_inv_mul C hC)

theorem norm_ginibrePinnedRelativeHeight_sub_one_le (H H' : M) (hH' : IsUnit H'.det) :
    ‖(H')⁻¹*H-1‖≤‖(H')⁻¹‖*‖H-H'‖ := by
  rw [show (H')⁻¹*H-1=(H')⁻¹*(H-H') by
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ hH']]
  exact norm_mul_le _ _

theorem norm_ginibrePinnedRelativeAngle_sub_one (Y Y' : U) :
    ‖(Y').valᴴ*Y.val-(1:M)‖=‖Y.val-Y'.val‖ := by
  rw [show (Y').valᴴ*Y.val-(1:M)=((Y')⁻¹).val*(Y.val-Y'.val) by
    change _=(Y').valᴴ*(Y.val-Y'.val)
    rw [Matrix.mul_sub,complexUnitary_conjTranspose_mul],
    CStarRing.norm_coe_unitary_mul]

end NHBandPoisson
