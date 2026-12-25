module

public import NHBandPoisson.OpenKernelBondColumns
public import NHBandPoisson.DeterminantColumnSplit

/-! The unforced moments are block diagonal between amplitude and
transverse columns. The latter are diagonal support masks. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

theorem openKernelNeighborMass_aligned_pos (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (b : Fin (n+1)) : 0 < openKernelNeighborMass (alignedVector a μ) b := by
  have hp : 0 < blockMass (alignedVector a μ) b := by
    rw [blockMass_alignedVector a μ b (hμ b).le]
    exact hμ b
  exact hp.trans_le (blockMass_le_openKernelNeighborMass _ _)

theorem kernelNormalizedCenteredMoment_transverse (hW : 0 < W) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1)) (hr : r ≠ (Fin.last n,d))
    (hc : c.2 ≠ a) (he : e.2 ≠ a) (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelNormalizedCenteredMoment a d μ r c e = if c=e ∧ OpenAdjacent r.1 c.1 then 1 else 0 := by
  have hsq : (Real.sqrt (3*W) : ℂ)*(Real.sqrt (3*W) : ℂ) = 3*(W : ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [kernelNormalizedCenteredMoment_formula a d z μ r c e hr hS,
    openPathColumnSource_transverse a μ r c hc,openPathColumnSource_transverse a μ r e he]
  change (Real.sqrt (3*W) : ℂ)*(Real.sqrt (3*W) : ℂ)*(entryVariance W : ℂ)* _ = _
  rw [hsq,three_width_mul_entryVariance hW,one_mul]
  have hv : alignedVector a μ e = 0 := by simp [alignedVector,he]
  rw [hv,mul_zero,zero_div,sub_zero]
  by_cases h : c=e
  · subst e
    simp
  · simp [h]

theorem kernelNormalizedCenteredMoment_bond_transverse (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c : Site W (n+1)) (e : Fin n)
    (hr : r ≠ (Fin.last n,d)) (hc : c.2 ≠ a)
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelNormalizedCenteredMoment a d μ r (e.castSucc,a) c = 0 := by
  rw [kernelNormalizedCenteredMoment_formula a d z μ r _ c hr hS,
    openPathColumnSource_transverse a μ r c hc]
  cases h : openPathColumnSource a μ r (e.castSucc,a) with
  | none => rfl
  | some p =>
    rcases p with ⟨j,t⟩
    have hJ := openPathColumnSource_bond_source a μ r e h
    have hj : j ≠ c := fun he ↦ hc ((congrArg Prod.snd he).symm.trans hJ)
    have hv : alignedVector a μ c = 0 := by simp [alignedVector,hc]
    simp [hj,hv]

theorem kernelNormalizedRowMean_distinguished_transverse (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (b : Fin (n+1)) (c : Site W (n+1)) (hc : c.2 ≠ a) :
    kernelNormalizedRowMean a d z μ (b,a) c = 0 := by
  by_cases hd : (b,a)=(Fin.last n,d)
  · have hn : c ≠ (Fin.last n,a) := fun h ↦ hc (congrArg Prod.snd h)
    unfold kernelNormalizedRowMean openPathSelectColumn
    rw [openPathColumnSource_transverse a μ (b,a) c hc]
    simp [kernelCofactorRowMean,hd,Pi.single_eq_of_ne hn]
  · rw [kernelNormalizedRowMean_transverse_column a d z μ (b,a) c hd hc]
    simp [show (b,a) ≠ c from fun h ↦ hc (congrArg Prod.snd h).symm]

theorem kernelUnforcedSpreadMoment_transverse (hW : 0 < W) (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (r c e : KernelUnforcedSites s) (hc : c.val.val.2 ≠ a) (he : e.val.val.2 ≠ a) :
    kernelUnforcedSpreadMoment d z μ s r c e =
      if c=e ∧ OpenAdjacent (kernelUnforcedBlock r) e.val.val.1 then 1 else 0 := by
  let t := kernelRetainedOutput a d r.val
  have ht : t.1 = kernelUnforcedBlock r := kernelRetainedOutput_block a d r.val
  have hS := openKernelNeighborMass_aligned_pos a μ hμ t.1
  have hC : kernelUnforcedCenteredMoment d μ s r c e =
      if c=e ∧ OpenAdjacent (kernelUnforcedBlock r) e.val.val.1 then 1 else 0 := by
    change kernelNormalizedCenteredMoment a d μ t c.val.val e.val.val = _
    rw [kernelNormalizedCenteredMoment_transverse hW a d z μ t _ _
      (kernelRetainedOutput_ne_dropped a d r.val) hc he hS,ht]
    by_cases h : c=e
    · subst e
      simp
    · have hn : c.val.val ≠ e.val.val := fun h' ↦ h (Subtype.ext (Subtype.ext h'))
      simp [h,hn]
  unfold kernelUnforcedSpreadMoment
  simp only [Matrix.add_apply,hC]
  by_cases h : (kernelUnforcedDistinguished d s (kernelUnforcedBlock r)).isSome = true
  · simp only [ite_eq_left h,kernelUnforcedBlockMean,Matrix.smul_apply,Matrix.vecMulVec_apply,
      kernelNormalizedRowMean_distinguished_transverse a d z μ _ _ hc,zero_mul,smul_zero,add_zero]
  · simp only [ite_eq_right h,Matrix.zero_apply,add_zero]

theorem kernelUnforcedSpreadMoment_bond_transverse (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (r c : KernelUnforcedSites s)
    (e : Fin n) (hc : c.val.val.2 ≠ a) :
    kernelUnforcedSpreadMoment d z μ s r (kernelUnforcedBondColumn d s hs e) c = 0 := by
  let t := kernelRetainedOutput a d r.val
  have hS := openKernelNeighborMass_aligned_pos a μ hμ t.1
  have hC : kernelUnforcedCenteredMoment d μ s r (kernelUnforcedBondColumn d s hs e) c = 0 :=
    kernelNormalizedCenteredMoment_bond_transverse a d z μ t c.val.val e
      (kernelRetainedOutput_ne_dropped a d r.val) hc hS
  unfold kernelUnforcedSpreadMoment
  simp only [Matrix.add_apply,hC,zero_add]
  split
  · simp [kernelUnforcedBlockMean,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      kernelNormalizedRowMean_distinguished_transverse a d z μ _ _ hc]
  · rfl

theorem kernelUnforcedSpreadMoment_bond_off_support (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (r c : KernelUnforcedSites s)
    (e : Fin n) (he : ¬PathIncident (kernelUnforcedBlock r) e) :
    kernelUnforcedSpreadMoment d z μ s r (kernelUnforcedBondColumn d s hs e) c = 0 := by
  let t := kernelRetainedOutput a d r.val
  let b := kernelUnforcedBlock r
  have ht : t.1 = b := kernelRetainedOutput_block a d r.val
  have hS := openKernelNeighborMass_aligned_pos a μ hμ t.1
  have hC : kernelUnforcedCenteredMoment d μ s r (kernelUnforcedBondColumn d s hs e) c = 0 := by
    change kernelNormalizedCenteredMoment a d μ t (e.castSucc,a) c.val.val = 0
    rw [kernelNormalizedCenteredMoment_formula a d z μ t _ _
      (kernelRetainedOutput_ne_dropped a d r.val) hS,
      openPathColumnSource_bond_eq_none a μ t e (ht.symm ▸ he)]
  have hm : kernelUnforcedBlockMean d z μ s b (kernelUnforcedBondColumn d s hs e) = 0 := by
    change openPathSelectColumn a μ (b,a) (e.castSucc,a) _ = 0
    simp [openPathSelectColumn,openPathColumnSource_bond_eq_none a μ (b,a) e he]
  unfold kernelUnforcedSpreadMoment
  simp only [Matrix.add_apply,hC,zero_add]
  split
  · have hm' : kernelUnforcedBlockMean d z μ s (kernelUnforcedBlock r) (kernelUnforcedBondColumn d s hs e) = 0 := hm
    simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,hm',zero_mul,smul_zero]
  · rfl

end NHBandPoisson
