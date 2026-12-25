module

public import NHBandPoisson.OpenKernelReferenceFactors
public import NHBandPoisson.OpenKernelBlockCardinality
public import NHBandPoisson.SubsetProfileSum
public import NHBandPoisson.CanonicalAllocationTables

/-! Group the actual unforced determinant by orientations and allocation
margins, with the exact binomial number of amplitude row selections. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W} {s : Finset (KernelRetainedSites a n)}

theorem sum_kernelOrientationMultiplicity (κ : OpenPathEdgeAssignment n) :
    ∑ b, kernelOrientationMultiplicity κ b = n := by
  have h (b : Fin (n+1)) : kernelOrientationMultiplicity κ b = subsetBlockProfile Finset.univ κ.val b := by
    rw [kernelOrientationMultiplicity,Fintype.card_subtype]
    rfl
  simp_rw [h]
  rw [sum_subsetBlockProfile,Finset.card_univ,Fintype.card_fin]

def kernelTransverseColumnCount (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) : ℕ :=
  W-1-kernelForcedLabelCount s b

noncomputable def kernelTransverseTableSum (r t : Fin (n+1) → ℕ) : ℝ :=
  ∑ B ∈ canonicalSupportedTables r t OpenAdjacent, tableFactorialWeight r t B

set_option maxHeartbeats 700000 in
theorem determinantMoment_kernelUnforced_transverse_byMargins (hW : 0 < W) (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (rows : Finset (KernelUnforcedSites s))
    (h : rows.card = (kernelUnforcedAmplitudeColumns s).card) :
    let cols := kernelUnforcedAmplitudeColumns s
    let f := assignmentComplEquiv rows cols h
    determinantMoment (fun i : {j // j ∉ rows} ↦ (kernelUnforcedTransverseMoment d z μ s i.val).submatrix
      (fun j ↦ (f j).val) (fun j ↦ (f j).val)) =
      (kernelTransverseTableSum (fun b ↦ kernelSurvivingRowCount s b - subsetBlockProfile rows kernelUnforcedBlock b)
        (kernelTransverseColumnCount s) : ℂ) := by
  let cols := kernelUnforcedAmplitudeColumns s
  let r (i : {j // j ∉ rows}) := kernelUnforcedBlock i.val
  let c (i : {j // j ∉ cols}) := kernelUnforcedBlock i.val
  let A := kernelSurvivingRowCount s
  let p := subsetBlockProfile rows kernelUnforcedBlock
  let t := kernelTransverseColumnCount s
  have ha (b : Fin (n+1)) : Fintype.card {i // r i=b} = A b-p b :=
    card_fiber_complement_subsetBlockProfile rows kernelUnforcedBlock b
  have ht (b : Fin (n+1)) : Fintype.card {j // c j=b} = t b :=
    card_kernelUnforcedTransverseColumnFiber d s hs b
  refine (determinantMoment_kernelUnforced_transverse hW d z μ hμ s rows h).trans ?_
  let R := {i : KernelUnforcedSites s // i ∉ rows}
  let C := {i : KernelUnforcedSites s // i ∉ cols}
  have he := sum_supportedAllocation_canonical (R := R) (C := C) r c
    (fun b ↦ A b-p b) t ha ht (@OpenAdjacent (n+1))
  unfold kernelTransverseTableSum
  convert he using 1
  · apply Finset.sum_congr
    · ext B
      simp only [Finset.mem_filter,mem_allocationTables_iff,r,c,cols]
      rfl

    · intro B _
      rfl

noncomputable def kernelOrientationAmplitudeProduct (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (s : Finset (KernelRetainedSites a n)) (κ : OpenPathEdgeAssignment n) : ℝ :=
  ∏ b, ((kernelOrientationMultiplicity κ b).factorial : ℝ) * kernelOrientationLocalFactor d z μ s κ b

noncomputable def kernelOrientationTableWeight (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (s : Finset (KernelRetainedSites a n)) (κ : OpenPathEdgeAssignment n) : ℝ :=
  let A := kernelSurvivingRowCount s
  let r := kernelOrientationMultiplicity κ
  (∏ b, (A b).choose (r b) : ℕ) * kernelOrientationAmplitudeProduct d z μ s κ *
    kernelTransverseTableSum (fun b ↦ A b-r b) (kernelTransverseColumnCount s)

set_option maxHeartbeats 1000000 in
/-- The exact unforced expansion, grouped by the bond orientations.
The determinant of each amplitude block is accompanied by the number
of ways to select that many rows in the block. -/
theorem determinantMoment_kernelUnforcedSpread_grouped (hW : 0 < W) (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) :
    (determinantMoment (kernelUnforcedSpreadMoment d z μ s)).re =
      ∑ κ : OpenPathEdgeAssignment n, kernelOrientationTableWeight d z μ s κ := by
  let cols := kernelUnforcedAmplitudeColumns s
  let A := kernelSurvivingRowCount s
  let t := kernelTransverseColumnCount s
  let p (rows : Finset (KernelUnforcedSites s)) := subsetBlockProfile rows kernelUnforcedBlock
  let r := @kernelOrientationMultiplicity n
  let L := kernelOrientationAmplitudeProduct d z μ s
  let T (u : Fin (n+1) → ℕ) := kernelTransverseTableSum (fun b ↦ A b-u b) t
  let R (rows : Finset (KernelUnforcedSites s)) :=
    if h : rows.card = cols.card then assignedMinorProduct (kernelUnforcedAmplitudeMoment d z μ s)
      (kernelUnforcedTransverseMoment d z μ s) rows cols h else 0
  have hOne (rows : Finset (KernelUnforcedSites s)) : (R rows).re =
      ∑ κ : OpenPathEdgeAssignment n, if p rows=r κ then L κ*T (r κ) else 0 := by
    by_cases h : rows.card=cols.card
    · unfold R
      rw [dite_eq_left h]
      change ((determinantMoment (kernelAmplitudeAssignedRows d z μ rows h)) *
          (determinantMoment (fun i : {j // j ∉ rows} ↦ (kernelUnforcedTransverseMoment d z μ s i.val).submatrix
            (fun j ↦ ((assignmentComplEquiv rows cols h) j).val)
            (fun j ↦ ((assignmentComplEquiv rows cols h) j).val)))).re = _
      rw [determinantMoment_kernelUnforced_transverse_byMargins hW d z μ hμ s hs rows h,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        determinantMoment_kernelUnforced_amplitude d z μ hμ hs rows h,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro κ _
      rw [kernelAmplitudeOrientationWeight_eq_localFactors hW d z μ hμ hs rows h κ]
      have he : (∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} = r κ b) ↔
          p rows=r κ := by
        simp_rw [show ∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} =
          p rows b from fun b ↦ card_fiber_subsetBlockProfile rows kernelUnforcedBlock b]
        exact funext_iff.symm
      by_cases hκ : p rows=r κ
      · rw [ite_eq_left (he.mpr hκ),ite_eq_left hκ]
        change L κ*T (p rows) = L κ*T (r κ)
        rw [hκ]
      · rw [ite_eq_right (fun h ↦ hκ (he.mp h)),ite_eq_right hκ,zero_mul]
    · unfold R
      rw [dite_eq_right h,Complex.zero_re]
      symm
      apply Finset.sum_eq_zero
      intro κ _
      apply ite_eq_right
      intro hp
      apply h
      rw [card_kernelUnforcedAmplitudeColumns d s hs, ← sum_subsetBlockProfile rows kernelUnforcedBlock]
      change ∑ b, p rows b=n
      rw [hp,sum_kernelOrientationMultiplicity]
  rw [determinantMoment_kernelUnforcedSpread_split d z μ hμ s hs,Complex.re_sum]
  change (∑ rows, (R rows).re) = _
  simp_rw [hOne]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro κ _
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter fun rows : Finset (KernelUnforcedSites s) ↦ p rows=r κ) =
      blockFilteredSubsets Finset.univ kernelUnforcedBlock (r κ) := by
    ext rows
    simp only [blockFilteredSubsets,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powerset,
      Finset.subset_univ,funext_iff]
    rfl
  rw [hfilter,Finset.sum_const,nsmul_eq_mul,card_blockFilteredSubsets]
  change (∏ b, (A b).choose (r κ b) : ℕ) * (L κ*T (r κ)) = _
  exact (mul_assoc _ _ _).symm

end NHBandPoisson
