module

public import NHBandPoisson.GinibreIntervalSketchPartition
public import NHBandPoisson.GinibreFinDyadicIntervals

/-! The normalized supremum over intervals is bounded by a weighted
sum of projected row maxima over binary levels. -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace NHBandPoisson

variable {L : ℕ} {U V : Type*} [Fintype U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "H" => EuclideanSpace ℝ U
local notation "E" => EuclideanSpace ℝ (Fin L × U)

theorem ginibreDyadicLevel_nonempty (d b : ℕ) : (Finset.range (2^(d-b))).Nonempty :=
  ⟨0,Finset.mem_range.mpr (Nat.pow_pos (by decide))⟩

def ginibreDyadicProjectionMaximum (B : Fin L → V →L[ℝ] H) (d b : ℕ) (x : E) : ℝ :=
  (Finset.range (2^(d-b))).sup' (ginibreDyadicLevel_nonempty d b)
    (fun j ↦ ‖ginibreIntervalProjection B (ginibreFinDyadicBlock L b j) x‖)

theorem ginibreDyadicProjectionMaximum_nonneg (B : Fin L → V →L[ℝ] H) (d b : ℕ) (x : E) :
    0≤ginibreDyadicProjectionMaximum B d b x :=
  (norm_nonneg (ginibreIntervalProjection B (ginibreFinDyadicBlock L b 0) x)).trans
    (Finset.le_sup' (f:=fun j ↦ ‖ginibreIntervalProjection B (ginibreFinDyadicBlock L b j) x‖)
      (Finset.mem_range.mpr (Nat.pow_pos (by decide))))

def ginibreDyadicProjectionEnvelope (B : Fin L → V →L[ℝ] H) (d : ℕ) (x : E) : ℝ :=
  ∑ b∈Finset.range (d+1), (2:ℝ)*Real.sqrt ((2:ℝ)^b)*ginibreDyadicProjectionMaximum B d b x

theorem ginibreDyadicProjectionEnvelope_nonneg (B : Fin L → V →L[ℝ] H) (d : ℕ) (x : E) :
    0≤ginibreDyadicProjectionEnvelope B d x :=
  Finset.sum_nonneg fun b _ ↦ mul_nonneg (by positivity) (ginibreDyadicProjectionMaximum_nonneg B d b x)

theorem abs_inner_ginibreCutIntervalNormalizedSketch_le_envelope
    (B : Fin L → V →L[ℝ] H) (v : V) (x : E) {l r d : ℕ} (hr : r≤2^d) :
    |⟪x, ginibreIntervalNormalizedSketch B (ginibreCutInterval L l r) v⟫_ℝ|≤
      ginibreDyadicProjectionEnvelope B d x := by
  classical
  rw [← biUnion_ginibreFinDyadicCover L hr]
  refine (abs_inner_ginibreIntervalNormalizedSketch_le_sum B v (ginibreDyadicCover d l r)
    (fun p ↦ ginibreFinDyadicBlock L p.1 p.2) (pairwiseDisjoint_ginibreFinDyadicCover L d l r) x).trans ?_
  unfold ginibreDyadicProjectionEnvelope
  rw [ginibreDyadicCover_eq_levelUnion,Finset.sum_biUnion (pairwiseDisjoint_ginibreDyadicCover_levels d l r)]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.sum_map]
  let m := ginibreDyadicProjectionMaximum B d b x
  let w := Real.sqrt ((2:ℝ)^b)
  change (∑ j∈ginibreDyadicMaximalIndices d b l r,
    Real.sqrt ((ginibreFinDyadicBlock L b j).card:ℝ)*
      ‖ginibreIntervalProjection B (ginibreFinDyadicBlock L b j) x‖)≤2*w*m
  calc
    _ ≤ ∑ j∈ginibreDyadicMaximalIndices d b l r, w*m := by
      apply Finset.sum_le_sum
      intro j hj
      have hCard : ((ginibreFinDyadicBlock L b j).card:ℝ)≤(2:ℝ)^b := by
        exact_mod_cast card_ginibreFinDyadicBlock_le L b j
      have hj' : j∈Finset.range (2^(d-b)) := (Finset.mem_filter.mp hj).1
      exact mul_le_mul (Real.sqrt_le_sqrt hCard)
        (Finset.le_sup' (f:=fun j ↦ ‖ginibreIntervalProjection B (ginibreFinDyadicBlock L b j) x‖) hj')
        (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ginibreDyadicMaximalIndices_card_le d b l r)
        (mul_nonneg (Real.sqrt_nonneg _) (ginibreDyadicProjectionMaximum_nonneg B d b x))

theorem ginibreLinearSupport_cutIntervals_le_envelope
    (B : Fin L → V →L[ℝ] H) (j : ℕ) (x : E) {d : ℕ} (hL : L≤2^d) :
    ginibreLinearSupport (ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j) x≤
      j*ginibreDyadicProjectionEnvelope B d x := by
  apply ginibreLinearSupport_disjointIntervals_le B _ j x (ginibreDyadicProjectionEnvelope_nonneg B d x)
  rintro s ⟨l,r,hr,rfl⟩ v
  exact abs_inner_ginibreCutIntervalNormalizedSketch_le_envelope B v x (hr.trans hL)

end NHBandPoisson
