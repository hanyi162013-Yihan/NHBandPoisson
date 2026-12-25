module

public import NHBandPoisson.OpenKernelGroupedOrientation

/-! Group the actual normalized cofactor by forced-label counts, with
all mass-dependent terms now in the dimensionless reference factors. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def kernelFullRowCapacity (W : ℕ) (l : Fin (n+1) → ℕ) (b : Fin (n+1)) : ℕ :=
  W - (if b=Fin.last n then 1 else 0) - l b

def kernelTransverseCapacity (W : ℕ) (l : Fin (n+1) → ℕ) (b : Fin (n+1)) : ℕ := W-1-l b

noncomputable def kernelRawOrientationTableCoefficient (A T : Fin (n+1) → ℕ) (κ : OpenPathEdgeAssignment n) : ℝ :=
  let r := kernelOrientationMultiplicity κ
  (∏ b, (A b).choose (r b) : ℕ) * (∏ b, ((r b).factorial : ℝ)) *
    kernelTransverseTableSum (fun b ↦ A b-r b) T

noncomputable def kernelReferenceLocalProduct (a d : Fin W) (z : ℂ) (A : Fin (n+1) → ℕ)
    (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n) : ℝ :=
  ∏ b, maskedReferenceLocalMinor (openPathSlots b) (openPathIncidentLog Fin.succ y b)
    (openPathIncidentLog Fin.castSucc y b) (kernelReferenceBeta a d A b) (‖z‖^2) (kernelOrientationSlots κ b)

theorem kernelReferenceLocalProduct_pos (a d : Fin W) (z : ℂ) (A : Fin (n+1) → ℕ)
    (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n) : 0 < kernelReferenceLocalProduct a d z A y κ := by
  unfold kernelReferenceLocalProduct
  exact Finset.prod_pos fun b _ ↦ maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots b) _ _
    (kernelReferenceBeta_nonneg a d A b) (sq_nonneg ‖z‖) (center_notMem_kernelOrientationSlots κ b)

noncomputable def kernelForcedProfileWeight (a d : Fin W) (z : ℂ) (y : Fin n → ℝ)
    (l : Fin (n+1) → ℕ) : ℝ :=
  let A := kernelFullRowCapacity W l
  let T := kernelTransverseCapacity W l
  (3*W*‖z‖^2)^(∑ b, l b) * ∑ κ : OpenPathEdgeAssignment n,
    kernelRawOrientationTableCoefficient A T κ * kernelReferenceLocalProduct a d z A y κ

theorem kernelOrientationTableWeight_eq_rawCoefficient (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n)) (κ : OpenPathEdgeAssignment n) :
    let l := kernelForcedLabelCount s
    kernelOrientationTableWeight d z μ s κ = kernelPathBondMassProduct μ *
      (kernelRawOrientationTableCoefficient (kernelFullRowCapacity W l) (kernelTransverseCapacity W l) κ *
        kernelReferenceLocalProduct a d z (kernelFullRowCapacity W l) (pathLogMassIncrements μ) κ) := by
  have hA : kernelFullRowCapacity W (kernelForcedLabelCount s) = kernelSurvivingRowCount s :=
    funext fun b ↦ (kernelSurvivingRowCount_eq s b).symm
  have hT : kernelTransverseCapacity W (kernelForcedLabelCount s) = kernelTransverseColumnCount s := rfl
  dsimp only
  rw [hA,hT]
  unfold kernelOrientationTableWeight kernelOrientationAmplitudeProduct kernelRawOrientationTableCoefficient
  rw [Finset.prod_mul_distrib, prod_kernelOrientationLocalFactor_eq_reference d z μ hμ s κ]
  change _ = _ * (_ * kernelReferenceLocalProduct a d z (kernelSurvivingRowCount s) (pathLogMassIncrements μ) κ)
  unfold kernelReferenceLocalProduct
  push_cast
  ring

set_option maxHeartbeats 900000 in
/-- The real cofactor moment is a sum over vectors of forced-label
counts. All choices with the same counts contribute the same term. -/
theorem determinantMoment_kernelNormalizedRetained_grouped (hW : 0 < W) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) :
    (determinantMoment (kernelNormalizedRetainedMoments a d z μ)).re = kernelPathBondMassProduct μ *
      ∑ l ∈ subsetBlockProfiles (kernelForcedCoordinates a d n) (fun r ↦ r.val.1),
        ((∏ b, (W - (if b=Fin.last n ∧ a≠d then 2 else 1)).choose (l b) : ℕ) : ℝ) *
          kernelForcedProfileWeight a d z (pathLogMassIncrements μ) l := by
  let u := kernelForcedCoordinates a d n
  let q : ℝ := 3*W*‖z‖^2
  let x := pathLogMassIncrements μ
  let K := kernelPathBondMassProduct μ
  let weight := kernelForcedProfileWeight a d z x
  have hWgt : kernelForcedDiagonalWeight W z = (q : ℂ) := by
    simp [q,kernelForcedDiagonalWeight,Complex.ofReal_mul]
  rw [determinantMoment_kernelNormalizedRetained_forced,Complex.re_sum]
  calc
    _ = ∑ s ∈ u.powerset, K * weight (kernelForcedLabelCount s) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hS : s ⊆ u := Finset.mem_powerset.mp hs
      rw [hWgt,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        determinantMoment_kernelRetainedUnforced_spread d z μ hμ s,
        determinantMoment_kernelUnforcedSpread_grouped hW d z μ hμ s hS]
      simp_rw [kernelOrientationTableWeight_eq_rawCoefficient d z μ hμ s]
      rw [← Finset.mul_sum]
      have hc : s.card = ∑ b, kernelForcedLabelCount s b :=
        (sum_subsetBlockProfile s (fun r ↦ r.val.1)).symm
      rw [hc]
      unfold weight kernelForcedProfileWeight
      change q^ (∑ b, kernelForcedLabelCount s b) * (K * _) = K * (q^ (∑ b, kernelForcedLabelCount s b) * _)
      exact mul_left_comm _ _ _
    _ = K * ∑ s ∈ u.powerset, weight (subsetBlockProfile s (fun r ↦ r.val.1)) := by
      rw [Finset.mul_sum]
      rfl
    _ = _ := by
      rw [sum_powerset_groupByBlockProfile]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      apply congrArg (Nat.cast : ℕ → ℝ)
      apply Finset.prod_congr rfl
      intro b _
      exact congrArg (fun j : ℕ ↦ j.choose (l b)) (card_kernelForcedBlockSites a d b)

end NHBandPoisson
