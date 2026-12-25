module

public import NHBandPoisson.OpenKernelSectorExpansion
public import NHBandPoisson.DeterminantLabelRepeats

/-! For a fixed set of amplitude rows, group the amplitude moment by the
compatible path orientations and factor it into repeated-row local minors. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W} {s : Finset (KernelRetainedSites a n)}

abbrev KernelAmplitudeRows (rows : Finset (KernelUnforcedSites s)) := {i // i ∈ rows}

def kernelAmplitudeRowBlock {rows : Finset (KernelUnforcedSites s)} (i : KernelAmplitudeRows rows) : Fin (n+1) :=
  kernelUnforcedBlock i.val

noncomputable def kernelAmplitudeColumnRelabeling (d : Fin W) (hs : s ⊆ kernelForcedCoordinates a d n)
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card) :
    KernelAmplitudeRows rows ≃ Fin n :=
  (assignmentEquiv rows (kernelUnforcedAmplitudeColumns s) h).trans (kernelUnforcedBondColumnEquiv d s hs).symm

noncomputable def kernelAmplitudeAssignedRows (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card)
    (i : KernelAmplitudeRows rows) : Matrix (KernelAmplitudeRows rows) (KernelAmplitudeRows rows) ℂ :=
  let f := assignmentEquiv rows (kernelUnforcedAmplitudeColumns s) h
  (kernelUnforcedAmplitudeMoment d z μ s i.val).submatrix (fun j ↦ (f j).val) (fun j ↦ (f j).val)

noncomputable def kernelAssignedAmplitudeBlockMoment (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card)
    (b : Fin (n+1)) : Matrix (KernelAmplitudeRows rows) (KernelAmplitudeRows rows) ℂ := by
  classical
  exact if hb : ∃ i : KernelAmplitudeRows rows, kernelAmplitudeRowBlock i=b then
    kernelAmplitudeAssignedRows d z μ rows h (Classical.choose hb) else 0

theorem kernelAmplitudeAssignedRows_posSemidef (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card)
    (i : KernelAmplitudeRows rows) : (kernelAmplitudeAssignedRows d z μ rows h i).PosSemidef :=
  (maskMoment_posSemidef _ (kernelUnforcedSpreadMoment_posSemidef d z μ s i.val)).submatrix _

theorem kernelAssignedAmplitudeBlockMoment_eq_row (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (rows : Finset (KernelUnforcedSites s))
    (h : rows.card = (kernelUnforcedAmplitudeColumns s).card) (i : KernelAmplitudeRows rows) :
    kernelAssignedAmplitudeBlockMoment d z μ rows h (kernelAmplitudeRowBlock i) =
      kernelAmplitudeAssignedRows d z μ rows h i := by
  classical
  have hi : ∃ j : KernelAmplitudeRows rows, kernelAmplitudeRowBlock j=kernelAmplitudeRowBlock i := ⟨i,rfl⟩
  rw [kernelAssignedAmplitudeBlockMoment,dite_eq_left hi]
  have he := kernelUnforcedSpreadMoment_eq_of_block_eq d z μ hμ s (Classical.choose hi).val i.val
    (Classical.choose_spec hi)
  unfold kernelAmplitudeAssignedRows kernelUnforcedAmplitudeMoment
  rw [he]

noncomputable def kernelAmplitudeOrientationWeight (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hs : s ⊆ kernelForcedCoordinates a d n) (rows : Finset (KernelUnforcedSites s))
    (h : rows.card = (kernelUnforcedAmplitudeColumns s).card) (κ : OpenPathEdgeAssignment n) : ℝ := by
  classical
  let col (i : KernelAmplitudeRows rows) := κ.val (kernelAmplitudeColumnRelabeling d hs rows h i)
  exact if ∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} =
      Fintype.card {i : KernelAmplitudeRows rows // col i=b} then
    ∏ b, ((Fintype.card {i : KernelAmplitudeRows rows // col i=b}).factorial : ℝ) *
      (labelColumnMinor col (kernelAssignedAmplitudeBlockMoment d z μ rows h) b).det.re else 0

/-- The actual amplitude moment is a sum of local determinant products,
with one repeated-row factorial per block and a zero term for a mismatched
orientation. -/
theorem determinantMoment_kernelUnforced_amplitude (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (hs : s ⊆ kernelForcedCoordinates a d n)
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card) :
    (determinantMoment (kernelAmplitudeAssignedRows d z μ rows h)).re =
      ∑ κ : OpenPathEdgeAssignment n, kernelAmplitudeOrientationWeight d z μ hs rows h κ := by
  let edge := kernelAmplitudeColumnRelabeling d hs rows h
  let block := @kernelAmplitudeRowBlock W n a s rows
  let f := assignmentEquiv rows (kernelUnforcedAmplitudeColumns s) h
  let M := kernelAmplitudeAssignedRows d z μ rows h
  let H := kernelAssignedAmplitudeBlockMoment d z μ rows h
  have hP (b : Fin (n+1)) : (H b).PosSemidef := by
    dsimp only [H,kernelAssignedAmplitudeBlockMoment]
    split
    · exact kernelAmplitudeAssignedRows_posSemidef _ _ _ _ _ _
    · exact Matrix.PosSemidef.zero
  have hMask (r j k : KernelAmplitudeRows rows) : M r j k =
      kernelUnforcedSpreadMoment d z μ s r.val (f j).val (f k).val := by
    change maskMoment (kernelUnforcedAmplitudeColumns s) (kernelUnforcedSpreadMoment d z μ s r.val)
      (f j).val (f k).val = _
    have hmem : (f j).val ∈ kernelUnforcedAmplitudeColumns s ∧ (f k).val ∈ kernelUnforcedAmplitudeColumns s :=
      ⟨(f j).property,(f k).property⟩
    simp only [maskMoment,Matrix.of_apply,ite_eq_left hmem]
  have he (j : KernelAmplitudeRows rows) : (f j).val = kernelUnforcedBondColumn d s hs (edge j) := by
    exact (congrArg Subtype.val ((kernelUnforcedBondColumnEquiv d s hs).apply_symm_apply (f j))).symm
  have hSupport (r j k : KernelAmplitudeRows rows)
      (hp : ¬PathIncident (block r) (edge j) ∨ ¬PathIncident (block r) (edge k)) : M r j k = 0 := by
    rw [hMask]
    rcases hp with hp | hp
    · rw [he j]
      exact kernelUnforcedSpreadMoment_bond_off_support d z μ hμ s hs r.val _ _ hp
    · have hH := (kernelUnforcedSpreadMoment_posSemidef d z μ s r.val).isHermitian.apply (f j).val (f k).val
      rw [he k, kernelUnforcedSpreadMoment_bond_off_support d z μ hμ s hs r.val _ _ hp,star_zero] at hH
      rw [he k]
      exact hH.symm
  change (determinantMoment M).re = _
  rw [determinantMoment_sum_pathAssignments block edge M hSupport,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro κ _
  have hEq : pathAssignmentMoment block edge M κ = labelRestrictedRepeatedMoment block (κ.val ∘ edge) H := by
    funext i
    ext j k
    have hH : H (block i)=M i := kernelAssignedAmplitudeBlockMoment_eq_row d z μ hμ rows h i
    simp [pathAssignmentMoment,labelRestrictedRepeatedMoment,maskMoment,hH]
  rw [hEq,determinantMoment_labelRestrictedRepeated _ _ _ hP]
  simp only [kernelAmplitudeOrientationWeight,Function.comp_apply,block,edge,H]
  split_ifs <;> rfl

end NHBandPoisson
