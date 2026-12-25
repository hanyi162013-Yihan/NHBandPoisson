module

public import NHBandPoisson.OpenKernelMomentSectors
public import NHBandPoisson.TransverseAllocationMoments

/-! Split the actual mixed determinant by the rows assigned to amplitude
columns, and count the remaining transverse assignments. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

noncomputable def kernelUnforcedAmplitudeMoment (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (r : KernelUnforcedSites s) :
    Matrix (KernelUnforcedSites s) (KernelUnforcedSites s) ℂ :=
  maskMoment (kernelUnforcedAmplitudeColumns s) (kernelUnforcedSpreadMoment d z μ s r)

noncomputable def kernelUnforcedTransverseMoment (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (r : KernelUnforcedSites s) :
    Matrix (KernelUnforcedSites s) (KernelUnforcedSites s) ℂ :=
  maskMoment (kernelUnforcedAmplitudeColumns s)ᶜ (kernelUnforcedSpreadMoment d z μ s r)

theorem kernelUnforcedSpreadMoment_cross_zero (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (r c e : KernelUnforcedSites s)
    (hc : c ∈ kernelUnforcedAmplitudeColumns s) (he : e ∉ kernelUnforcedAmplitudeColumns s) :
    kernelUnforcedSpreadMoment d z μ s r c e = 0 := by
  let φ := kernelUnforcedBondColumnEquiv d s hs
  let j := φ.symm ⟨c,hc⟩
  have hj : kernelUnforcedBondColumn d s hs j=c := congrArg Subtype.val (φ.apply_symm_apply ⟨c,hc⟩)
  rw [← hj]
  exact kernelUnforcedSpreadMoment_bond_transverse d z μ hμ s hs r e j
    (fun h ↦ he ((mem_kernelUnforcedAmplitudeColumns s e).mpr h))

theorem kernelUnforcedSpreadMoment_eq_sectors (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (r : KernelUnforcedSites s) :
    kernelUnforcedSpreadMoment d z μ s r =
      kernelUnforcedAmplitudeMoment d z μ s r + kernelUnforcedTransverseMoment d z μ s r := by
  ext c e
  by_cases hc : c.val.val.2=a
  · by_cases he : e.val.val.2=a
    · simp [kernelUnforcedAmplitudeMoment,kernelUnforcedTransverseMoment,maskMoment,hc,he]
    · have h := kernelUnforcedSpreadMoment_cross_zero d z μ hμ s hs r c e
        ((mem_kernelUnforcedAmplitudeColumns s c).mpr hc)
        (fun h ↦ he ((mem_kernelUnforcedAmplitudeColumns s e).mp h))
      simpa [kernelUnforcedAmplitudeMoment,kernelUnforcedTransverseMoment,maskMoment,hc,he] using h
  · by_cases he : e.val.val.2=a
    · have h := (kernelUnforcedSpreadMoment_posSemidef d z μ s r).isHermitian.apply c e
      rw [kernelUnforcedSpreadMoment_cross_zero d z μ hμ s hs r e c
        ((mem_kernelUnforcedAmplitudeColumns s e).mpr he)
        (fun h ↦ hc ((mem_kernelUnforcedAmplitudeColumns s c).mp h)),star_zero] at h
      simpa [kernelUnforcedAmplitudeMoment,kernelUnforcedTransverseMoment,maskMoment,hc,he] using h.symm
    · simp [kernelUnforcedAmplitudeMoment,kernelUnforcedTransverseMoment,maskMoment,hc,he]

/-- Each amplitude row selection contributes its amplitude minor and
a transverse minor on the complementary rows and columns. -/
theorem determinantMoment_kernelUnforcedSpread_split (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) :
    determinantMoment (kernelUnforcedSpreadMoment d z μ s) =
      ∑ rows : Finset (KernelUnforcedSites s), if h : rows.card = (kernelUnforcedAmplitudeColumns s).card then
        assignedMinorProduct (kernelUnforcedAmplitudeMoment d z μ s) (kernelUnforcedTransverseMoment d z μ s)
          rows (kernelUnforcedAmplitudeColumns s) h else 0 := by
  rw [show kernelUnforcedSpreadMoment d z μ s = _ from funext
    (kernelUnforcedSpreadMoment_eq_sectors d z μ hμ s hs)]
  apply determinantMoment_split_columns
  · intro r j k h
    rcases h with h | h <;>
      simp only [mem_kernelUnforcedAmplitudeColumns] at h <;> simp [kernelUnforcedAmplitudeMoment,maskMoment,h]
  · intro r j k h
    rcases h with h | h <;>
      simp only [mem_kernelUnforcedAmplitudeColumns] at h <;> simp [kernelUnforcedTransverseMoment,maskMoment,h]
  · intro r
    exact maskMoment_posSemidef _ (kernelUnforcedSpreadMoment_posSemidef d z μ s r)
  · intro r
    exact maskMoment_posSemidef _ (kernelUnforcedSpreadMoment_posSemidef d z μ s r)

set_option maxHeartbeats 500000 in
/-- For a fixed row selection, the transverse minor is the exact sum
over open-supported tables for the complementary row and column fibers. -/
theorem determinantMoment_kernelUnforced_transverse (hW : 0 < W) (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card) :
    let cols := kernelUnforcedAmplitudeColumns s
    let f := assignmentComplEquiv rows cols h
    let r (i : {j // j ∉ rows}) := kernelUnforcedBlock i.val
    let c (i : {j // j ∉ cols}) := kernelUnforcedBlock i.val
    determinantMoment (fun i : {j // j ∉ rows} ↦ (kernelUnforcedTransverseMoment d z μ s i.val).submatrix
      (fun j ↦ (f j).val) (fun j ↦ (f j).val)) =
      ∑ B ∈ (allocationTables r c).filter (fun B ↦ ∀ l j, ¬OpenAdjacent l j → B l j=0),
        allocationTableMultiplicity r c B := by
  let cols := kernelUnforcedAmplitudeColumns s
  let f := assignmentComplEquiv rows cols h
  let r (i : {j // j ∉ rows}) := kernelUnforcedBlock i.val
  let c (i : {j // j ∉ cols}) := kernelUnforcedBlock i.val
  let R := {j : KernelUnforcedSites s // j ∉ rows}
  let C := {j : KernelUnforcedSites s // j ∉ cols}
  let A (i : R) : Matrix R R ℂ :=
    (kernelUnforcedTransverseMoment d z μ s i.val).submatrix (fun j ↦ (f j).val) (fun j ↦ (f j).val)
  let D (i : R) : Matrix R R ℂ :=
    Matrix.diagonal (fun j ↦ if OpenAdjacent (r i) (c (f j)) then 1 else 0)
  have he : A = D := by
    funext i
    ext j k
    change kernelUnforcedTransverseMoment d z μ s i.val (f j).val (f k).val =
      Matrix.diagonal (fun l : R ↦ if OpenAdjacent (r i) (c (f l)) then (1 : ℂ) else 0) j k
    have ha (u : R) : (f u).val.val.val.2 ≠ a :=
      fun hh ↦ (f u).property ((mem_kernelUnforcedAmplitudeColumns s _).mpr hh)
    have hh (u : R) : (f u).val ∈ (kernelUnforcedAmplitudeColumns s)ᶜ :=
      Finset.mem_compl.mpr (f u).property
    simp only [kernelUnforcedTransverseMoment,maskMoment,Matrix.of_apply,hh,and_self,ite_true]
    rw [kernelUnforcedSpreadMoment_transverse hW d z μ hμ s _ _ _ (ha j) (ha k)]
    by_cases h' : j=k
    · subst k
      simp only [Matrix.diagonal_apply_eq,eq_self,true_and]
      by_cases hp : OpenAdjacent (r i) (c (f j))
      · exact (ite_eq_left (show OpenAdjacent (kernelUnforcedBlock i.val) (f j).val.val.val.1 from hp)).trans
          (ite_eq_left hp).symm
      · exact (ite_eq_right (show ¬ OpenAdjacent (kernelUnforcedBlock i.val) (f j).val.val.val.1 from hp)).trans
          (ite_eq_right hp).symm
    · have hn : (f j).val ≠ (f k).val := fun e ↦ h' (f.injective (Subtype.ext e))
      simp [h',hn]
  let T : Finset (Fin (n+1) → Fin (n+1) → ℕ) :=
    (allocationTables r c).filter (fun B ↦ ∀ l j, ¬OpenAdjacent l j → B l j=0)
  change determinantMoment A = ∑ B ∈ T, allocationTableMultiplicity r c B
  have hr : determinantMoment D = ∑ B ∈ T, allocationTableMultiplicity r c B := by
    have hraw := @determinantMoment_supportedTransverse R C (Fin (n+1)) (Fin (n+1))
      _ _ _ _ _ _ _ _ (f : R ≃ C) r c (@OpenAdjacent (n+1)) (fun i j ↦ inferInstanceAs (Decidable (OpenAdjacent i j)))
    unfold D T
    convert hraw using 1
    apply Finset.sum_congr
    · apply Finset.ext
      intro B
      simp only [Finset.mem_filter]
    · intro B _
      rfl
  exact (congrArg determinantMoment he).trans hr

end NHBandPoisson
