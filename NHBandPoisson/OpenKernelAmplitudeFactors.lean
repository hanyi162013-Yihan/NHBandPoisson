module

public import NHBandPoisson.OpenKernelAmplitudeExpansion
public import NHBandPoisson.OpenKernelLocalBondMoment

/-! Evaluate the amplitude minors on their actual assigned bonds. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W} {s : Finset (KernelRetainedSites a n)}

abbrev KernelAssignedBonds (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) := {e : Fin n // κ.val e=b}

def kernelOrientationMultiplicity (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) : ℕ :=
  Fintype.card (KernelAssignedBonds κ b)

noncomputable def kernelOrientationLocalFactor (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) : ℝ :=
  let S := openKernelNeighborMass (alignedVector a μ) b
  let x (e : KernelAssignedBonds κ b) := μ (pathBondOutwardVertex b e.val)
  (∏ e, x e) * (1 + (kernelLocalAmplitudeTilt d z μ s b-1) * ∑ e, x e / S)

set_option maxHeartbeats 800000 in
/-- With matching row and bond counts, a local minor depends only on the
assigned bonds and the number of surviving rows in its block. -/
theorem detre_kernelAssignedAmplitudeBlock (hW : 0 < W) (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (hs : s ⊆ kernelForcedCoordinates a d n)
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card)
    (κ : OpenPathEdgeAssignment n) (b : Fin (n+1))
    (hc : Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} =
      kernelOrientationMultiplicity κ b) :
    let col (i : KernelAmplitudeRows rows) := κ.val (kernelAmplitudeColumnRelabeling d hs rows h i)
    (labelColumnMinor col (kernelAssignedAmplitudeBlockMoment d z μ rows h) b).det.re =
      kernelOrientationLocalFactor d z μ s κ b := by
  let I := KernelAmplitudeRows rows
  let F := KernelAssignedBonds κ b
  let edge : I ≃ Fin n := kernelAmplitudeColumnRelabeling d hs rows h
  let col (i : I) := κ.val (edge i)
  let e : {i : I // col i=b} ≃ F := edge.subtypeEquiv fun _ ↦ Iff.rfl
  let H := kernelAssignedAmplitudeBlockMoment d z μ rows h
  let S := openKernelNeighborMass (alignedVector a μ) b
  let x (i : F) := μ (pathBondOutwardVertex b i.val)
  let v (i : F) := (pathBondLocalSign b i.val : ℂ)
  let τ := kernelLocalAmplitudeTilt d z μ s b
  let L := labelColumnMinor col H b
  let N : Matrix F F ℂ := (S : ℂ) • bondLocalMoment (fun i ↦ x i/S) v τ
  have hS : 0 < S := openKernelNeighborMass_aligned_pos a μ hμ b
  have hN : (L.submatrix e.symm e.symm) = N := by
    by_cases hf : Nonempty F
    · have hr : Nonempty {i : I // kernelAmplitudeRowBlock i=b} := Fintype.card_pos_iff.mp
        (hc ▸ (Fintype.card_pos_iff.mpr hf : 0 < Fintype.card F))
      obtain ⟨r,hr⟩ := Classical.choice hr
      have hH : H b = kernelAmplitudeAssignedRows d z μ rows h r := by
        rw [← hr]
        exact kernelAssignedAmplitudeBlockMoment_eq_row d z μ hμ rows h r
      let f := assignmentEquiv rows (kernelUnforcedAmplitudeColumns s) h
      have hcol (i : F) : (f (e.symm i).val).val = kernelUnforcedBondColumn d s hs i.val := by
        have he : edge (e.symm i).val = i.val := congrArg Subtype.val (e.apply_symm_apply i)
        have hf' (j : I) : (f j).val = kernelUnforcedBondColumn d s hs (edge j) :=
          (congrArg Subtype.val ((kernelUnforcedBondColumnEquiv d s hs).apply_symm_apply (f j))).symm
        rw [hf',he]
      ext i j
      change H b (e.symm i).val (e.symm j).val = N i j
      rw [hH]
      change maskMoment (kernelUnforcedAmplitudeColumns s) (kernelUnforcedSpreadMoment d z μ s r.val)
        (f (e.symm i).val).val (f (e.symm j).val).val = N i j
      have hmem : (f (e.symm i).val).val ∈ kernelUnforcedAmplitudeColumns s ∧
          (f (e.symm j).val).val ∈ kernelUnforcedAmplitudeColumns s :=
        ⟨(f (e.symm i).val).property,(f (e.symm j).val).property⟩
      simp only [maskMoment,Matrix.of_apply,ite_eq_left hmem]
      rw [hcol i,hcol j]
      have hb : kernelUnforcedBlock r.val=b := hr
      have hi : PathIncident b i.val :=
        Eq.mp (congrArg (fun u ↦ PathIncident u i.val) i.property) (κ.property i.val)
      have hj : PathIncident b j.val :=
        Eq.mp (congrArg (fun u ↦ PathIncident u j.val) j.property) (κ.property j.val)
      have hm := kernelUnforcedSpreadMoment_eq_localBond hW d z μ hμ s hs r.val i.val j.val (hb.symm ▸ hi) (hb.symm ▸ hj)
      rw [hm,hb]
      have hm' := bondLocalMoment_submatrix (Subtype.val : F → Fin n) Subtype.val_injective
        (fun i ↦ μ (pathBondOutwardVertex b i)/S) (fun i ↦ (pathBondLocalSign b i : ℂ)) τ
      exact congrArg (fun M : Matrix F F ℂ ↦ (S : ℂ)*M i j) hm'
    · let : IsEmpty F := not_nonempty_iff.mp hf
      ext i
      exact isEmptyElim i
  have hdet : L.det = N.det := by
    rw [← Matrix.det_submatrix_equiv_self e.symm L,hN]
  change L.det.re = _
  rw [hdet]
  unfold N
  have hv (i : F) : ‖v i‖=1 := norm_pathBondLocalSign_complex b i.val
  rw [Matrix.det_smul, det_bondLocalMoment _ v hv]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hp : S ^ Fintype.card F * (∏ i : F, x i / S) = ∏ i, x i := by
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hS.ne')]
  change S ^ Fintype.card F * ((∏ i : F, x i/S) * (1 + (τ-1) * ∑ i : F, x i/S)) = _
  rw [← mul_assoc,hp]
  rfl

theorem kernelAmplitudeOrientationWeight_eq_localFactors (hW : 0 < W) (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (hs : s ⊆ kernelForcedCoordinates a d n)
    (rows : Finset (KernelUnforcedSites s)) (h : rows.card = (kernelUnforcedAmplitudeColumns s).card)
    (κ : OpenPathEdgeAssignment n) :
    kernelAmplitudeOrientationWeight d z μ hs rows h κ =
      if ∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} =
          kernelOrientationMultiplicity κ b then
        ∏ b, ((kernelOrientationMultiplicity κ b).factorial : ℝ) * kernelOrientationLocalFactor d z μ s κ b
      else 0 := by
  let col (i : KernelAmplitudeRows rows) := κ.val (kernelAmplitudeColumnRelabeling d hs rows h i)
  have hc (b : Fin (n+1)) : Fintype.card {i : KernelAmplitudeRows rows // col i=b} = kernelOrientationMultiplicity κ b := by
    exact Fintype.card_congr ((kernelAmplitudeColumnRelabeling d hs rows h).subtypeEquiv
      (p := fun i ↦ col i=b) (q := fun e ↦ κ.val e=b) fun _ ↦ Iff.rfl)
  have he : (∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} =
      Fintype.card {i : KernelAmplitudeRows rows // col i=b}) ↔
    (∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} = kernelOrientationMultiplicity κ b) := by
    simp_rw [hc]
  unfold kernelAmplitudeOrientationWeight
  change (if ∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} =
        Fintype.card {i : KernelAmplitudeRows rows // col i=b} then
    ∏ b, ((Fintype.card {i : KernelAmplitudeRows rows // col i=b}).factorial : ℝ) *
      (labelColumnMinor col (kernelAssignedAmplitudeBlockMoment d z μ rows h) b).det.re else 0) = _
  by_cases hb : ∀ b, Fintype.card {i : KernelAmplitudeRows rows // kernelAmplitudeRowBlock i=b} =
      kernelOrientationMultiplicity κ b
  · rw [ite_eq_left (he.mpr hb),ite_eq_left hb]
    apply Finset.prod_congr rfl
    intro b _
    rw [hc b,detre_kernelAssignedAmplitudeBlock hW d z μ hμ hs rows h κ b (hb b)]
  · rw [ite_eq_right (fun h ↦ hb (he.mp h)),ite_eq_right hb]

end NHBandPoisson
