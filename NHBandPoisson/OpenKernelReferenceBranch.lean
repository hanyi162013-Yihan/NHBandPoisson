module

public import NHBandPoisson.KernelFullTableWeight

/-! The complete (D.2) allocation sum for one specified omitted row. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def kernelAllForcedProfiles (W n : ℕ) : Finset (Fin (n+1) → ℕ) :=
  Finset.univ.image (fun f : Fin (n+1) → Fin W ↦ fun b ↦ (f b).val)

theorem mem_kernelAllForcedProfiles (hW : 0 < W) (l : Fin (n+1) → ℕ) :
    l ∈ kernelAllForcedProfiles W n ↔ ∀ b, l b ≤ W-1 := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    intro b
    change (f b).val ≤ W-1

    have := (f b).isLt
    omega
  · intro h
    exact Finset.mem_image.mpr ⟨fun b ↦ ⟨l b,by have := h b; omega⟩,Finset.mem_univ _,rfl⟩

theorem mem_kernelActualForcedProfiles (a d : Fin W) (l : Fin (n+1) → ℕ) :
    l ∈ subsetBlockProfiles (kernelForcedCoordinates a d n) (fun r ↦ r.val.1) ↔
      ∀ b, l b ≤ kernelForcedCapacity a d b := by
  rw [mem_subsetBlockProfiles_iff]
  have h (b : Fin (n+1)) : subsetBlockProfile (kernelForcedCoordinates a d n) (fun r ↦ r.val.1) b =
      kernelForcedCapacity a d b := card_kernelForcedBlockSites a d b
  simp_rw [h]

noncomputable def kernelReferenceProfileSum (a d : Fin W) (z : ℂ)
    (y : Fin n → ℝ) (l : Fin (n+1) → ℕ) : ℝ :=
  let A := kernelFullRowCapacity W l
  kernelForcedEndpointFactor a d l * ∑ κ : OpenPathEdgeAssignment n,
    ∑ B ∈ kernelMarkedFullTables W l κ,
      kernelReferenceTableProduct ((W : ℝ)*‖z‖^2) l A B * kernelNormalizedMarkProduct W κ B *
        kernelReferenceLocalProduct a d z A y κ

noncomputable def kernelReferenceBranchSum (a d : Fin W) (z : ℂ) (y : Fin n → ℝ) : ℝ :=
  ∑ l ∈ kernelAllForcedProfiles W n, kernelReferenceProfileSum a d z y l

theorem kernelReferenceProfileSum_eq_zero_of_unavailable (hW : 2 ≤ W) (a d : Fin W) (z : ℂ)
    (y : Fin n → ℝ) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1)
    (hn : ¬∀ b, l b ≤ kernelForcedCapacity a d b) : kernelReferenceProfileSum a d z y l = 0 := by
  simp only [not_forall,not_le] at hn
  obtain ⟨b,hb⟩ := hn
  have ht : b=Fin.last n ∧ a≠d := by
    by_contra h
    have he : kernelForcedCapacity a d b=W-1 := by simp [kernelForcedCapacity,h]
    exact (not_lt_of_ge (hl b)) (he ▸ hb)
  have hL : l (Fin.last n)=W-1 := by
    have hlt : W-2<l (Fin.last n) := by
      simpa [kernelForcedCapacity,ht] using hb
    have h := hl (Fin.last n)
    omega
  simp [kernelReferenceProfileSum,kernelForcedEndpointFactor,ht.2,hL]

/-- For a fixed forced profile the actual factorial sum equals the
reference probability sum with a mass-independent common multiplier. -/
theorem kernelForcedProfileWeight_eq_reference (hW : 2 ≤ W) (a d : Fin W) (z : ℂ)
    (y : Fin n → ℝ) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) :
    ((∏ b, (kernelForcedCapacity a d b).choose (l b) : ℕ) : ℝ) * kernelForcedProfileWeight a d z y l =
      kernelReferenceConstant W n (‖z‖^2) * kernelReferenceProfileSum a d z y l := by
  let A := kernelFullRowCapacity W l
  let T := kernelTransverseCapacity W l
  let C := kernelReferenceConstant W n (‖z‖^2)
  let P : ℝ := ∏ b, ((kernelForcedCapacity a d b).choose (l b) : ℝ)
  let X : ℝ := (3*(W : ℝ)*‖z‖^2)^(∑ b, l b)
  let η := kernelForcedEndpointFactor a d l
  let V := kernelReferenceLocalProduct a d z A y
  let t := (W : ℝ)*‖z‖^2
  rw [Nat.cast_prod]
  unfold kernelForcedProfileWeight kernelReferenceProfileSum
  simp_rw [kernelRawOrientationTableCoefficient_eq_fullTables (show 0 < W by omega) l hl]
  change P * (X * ∑ κ : OpenPathEdgeAssignment n,
      (∑ B ∈ kernelMarkedFullTables W l κ, tableFactorialWeight A T B * pathMarkedCellProduct κ B) * V κ) =
    C * (η * ∑ κ : OpenPathEdgeAssignment n, ∑ B ∈ kernelMarkedFullTables W l κ,
      kernelReferenceTableProduct t l A B * kernelNormalizedMarkProduct W κ B * V κ)
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  apply Finset.sum_congr rfl
  intro B hB
  have hs : ∀ b j, ¬OpenAdjacent b j → B b j=0 :=
    ((mem_canonicalSupportedTables A A OpenAdjacent B).mp (Finset.mem_filter.mp hB).1).2.2
  have h := kernelFullTableWeight_eq_reference hW a d (‖z‖^2) l hl κ B hs
  change P*X*tableFactorialWeight A T B*pathMarkedCellProduct κ B =
    C*η*kernelReferenceTableProduct t l A B*kernelNormalizedMarkProduct W κ B at h
  linear_combination (V κ)*h

/-- The actual normalized cofactor moment has the exact Appendix D table
law in either terminal omission branch. -/
theorem determinantMoment_kernelNormalizedRetained_reference (hW : 2 ≤ W) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) :
    (determinantMoment (kernelNormalizedRetainedMoments a d z μ)).re =
      kernelPathBondMassProduct μ * kernelReferenceConstant W n (‖z‖^2) *
        kernelReferenceBranchSum a d z (pathLogMassIncrements μ) := by
  let U := subsetBlockProfiles (kernelForcedCoordinates a d n) (fun r ↦ r.val.1)
  let y := pathLogMassIncrements μ
  let C := kernelReferenceConstant W n (‖z‖^2)
  have hU (l : Fin (n+1) → ℕ) (hl : l ∈ U) (b : Fin (n+1)) : l b ≤ W-1 :=
    ((mem_kernelActualForcedProfiles a d l).mp hl b).trans (kernelForcedCapacity_le a d b)
  rw [determinantMoment_kernelNormalizedRetained_grouped (show 0 < W by omega) a d z μ hμ, mul_assoc]
  congr 1
  calc
    _ = ∑ l ∈ U, C * kernelReferenceProfileSum a d z y l := by
      apply Finset.sum_congr rfl
      intro l hl
      exact kernelForcedProfileWeight_eq_reference hW a d z y l (hU l hl)
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold kernelReferenceBranchSum
      congr 1
      apply Finset.sum_subset
      · intro l hl
        exact (mem_kernelAllForcedProfiles (show 0 < W by omega) l).mpr (hU l hl)
      · intro l hl hn
        exact kernelReferenceProfileSum_eq_zero_of_unavailable hW a d z y l
          ((mem_kernelAllForcedProfiles (show 0 < W by omega) l).mp hl)
          (fun h ↦ hn ((mem_kernelActualForcedProfiles a d l).mpr h))

end NHBandPoisson
