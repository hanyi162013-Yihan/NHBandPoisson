module

public import NHBandPoisson.GrowingDensityPinnedReferenceCoefficient
public import NHBandPoisson.GrowingDensityPinnedPrefactor

/-! The complete arbitrary-pin allocation sum, with its branch factor
and all orientations, in independent reference-table units. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def growingDensityPinnedRawForcedProfileWeight (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (q : ℝ) (y : Fin n → ℝ) (l : Fin (n+1) → ℕ) : ℝ :=
  let A := growingDensityPinnedTableCapacity W r l
  let T := kernelTransverseCapacity W l
  (3*(W:ℝ)*q)^(∑ b, l b)*∑ κ : OpenPathEdgeAssignment n,
    kernelRawOrientationTableCoefficient A T κ *
      ∏ j, growingDensityPinnedFixedSignRowFactor W r transverse A q y κ j

def growingDensityPinnedRawBranchSum (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (q : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ l ∈ kernelAllForcedProfiles W n,
    (∏ b, ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ))*
      growingDensityPinnedRawForcedProfileWeight W r transverse q y l

theorem growingDensityPinnedRawForcedProfileWeight_eq_reference (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (y : Fin n → ℝ) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) :
    (∏ b, ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ))*
      growingDensityPinnedRawForcedProfileWeight W r transverse q y l =
    kernelReferenceConstant W n q*∑ κ : OpenPathEdgeAssignment n,
      ∑ B ∈ canonicalSupportedTables (growingDensityPinnedTableCapacity W r l)
        (growingDensityPinnedTableCapacity W r l) OpenAdjacent,
          growingDensityPinnedFixedSignTableWeight W r transverse κ q y ⟨l,B⟩ := by
  let A := growingDensityPinnedTableCapacity W r l
  let T := kernelTransverseCapacity W l
  let C := kernelReferenceConstant W n q
  let P : ℝ := ∏ b, ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ)
  let X : ℝ := (3*(W:ℝ)*q)^(∑ b, l b)
  let U (κ : OpenPathEdgeAssignment n) := ∏ j, growingDensityPinnedFixedSignRowFactor W r transverse A q y κ j
  unfold growingDensityPinnedRawForcedProfileWeight
  simp_rw [kernelRawOrientationTableCoefficient_eq_growingDensityPinnedFullTables
    (show 0 < W by omega) r l hl]
  change P*(X*∑ κ : OpenPathEdgeAssignment n,
    (∑ B ∈ canonicalSupportedTables A A OpenAdjacent,
      tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B)*U κ) = _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  apply Finset.sum_congr rfl
  intro B hB
  have hs := ((mem_canonicalSupportedTables A A OpenAdjacent B).mp hB).2.2
  have h := growingDensityPinnedFullTableWeight_eq_reference hW r transverse q l hl κ B hs
  change P*X*tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B =
    C*growingDensityPinnedReferenceBranchFactor W r transverse A*growingDensityPinnedTableReferenceWeight W r q ⟨l,B⟩*
      ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ ⟨l,B⟩ e at h
  change P*(X*((tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B)*U κ)) =
    C*(growingDensityPinnedTableReferenceWeight W r q ⟨l,B⟩*
      ((growingDensityPinnedReferenceBranchFactor W r transverse A*
        ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ ⟨l,B⟩ e)*U κ))
  linear_combination (U κ)*h

theorem growingDensityPinnedRawBranchSum_eq_reference (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (y : Fin n → ℝ) :
    growingDensityPinnedRawBranchSum W r transverse q y =
      kernelReferenceConstant W n q*∑ κ : OpenPathEdgeAssignment n,
        growingDensityPinnedFixedSignTableNormalizer W r transverse κ q y := by
  unfold growingDensityPinnedRawBranchSum
  calc
    _ = ∑ l ∈ kernelAllForcedProfiles W n, kernelReferenceConstant W n q*
        ∑ κ : OpenPathEdgeAssignment n,
          ∑ B ∈ canonicalSupportedTables (growingDensityPinnedTableCapacity W r l)
            (growingDensityPinnedTableCapacity W r l) OpenAdjacent,
            growingDensityPinnedFixedSignTableWeight W r transverse κ q y ⟨l,B⟩ := by
      apply Finset.sum_congr rfl
      intro l hl
      exact growingDensityPinnedRawForcedProfileWeight_eq_reference hW r transverse q y l
        ((mem_kernelAllForcedProfiles (show 0 < W by omega) l).mp hl)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro κ _
      unfold growingDensityPinnedFixedSignTableNormalizer growingDensityPinnedFeasibleTables
      rw [Finset.sum_sigma]

end NHBandPoisson
