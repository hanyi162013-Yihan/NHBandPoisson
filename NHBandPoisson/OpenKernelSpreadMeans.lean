module

public import NHBandPoisson.OpenKernelForcedDiagonals
public import NHBandPoisson.BlockMeanSpread

/-! Spread the surviving distinguished amplitude mean over the
unforced rows in its block, separately in each endpoint branch. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

abbrev KernelUnforcedSites (s : Finset (KernelRetainedSites a n)) :=
  {i : KernelRetainedSites a n // i ∉ s}

def kernelUnforcedBlock {s : Finset (KernelRetainedSites a n)} (r : KernelUnforcedSites s) : Fin (n+1) :=
  r.val.val.1

def kernelUnforcedDistinguished (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (b : Fin (n+1)) : Option (KernelUnforcedSites s) :=
  let p := Equiv.swap ((Fin.last n,a) : Site W (n+1)) (Fin.last n,d) (b,a)
  if h : p ≠ (Fin.last n,a) then
    let r : KernelRetainedSites a n := ⟨p,h⟩
    if hr : r ∉ s then some ⟨r,hr⟩ else none
  else none

theorem kernelUnforcedDistinguished_eq_some_iff (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (b : Fin (n+1)) (r : KernelUnforcedSites s) :
    kernelUnforcedDistinguished d s b = some r ↔ kernelRetainedOutput a d r.val = (b,a) := by
  let τ : Equiv.Perm (Site W (n+1)) := Equiv.swap (Fin.last n,a) (Fin.last n,d)
  have hswap : ∀ p, τ (τ p) = p := Equiv.swap_apply_self _ _
  constructor
  · intro h
    unfold kernelUnforcedDistinguished at h
    change (if hp : τ (b,a) ≠ (Fin.last n,a) then
      if hs : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) ∉ s then some ⟨⟨τ (b,a),hp⟩,hs⟩ else none
      else none) = some r at h
    split at h
    · split at h
      · have he := congrArg (fun x : KernelUnforcedSites s ↦ x.val.val) (Option.some.inj h)
        change τ (b,a) = r.val.val at he
        change τ r.val.val = (b,a)
        rw [← he,hswap]
      · simp at h
    · simp at h
  · intro h
    change τ r.val.val = (b,a) at h
    have he : τ (b,a) = r.val.val := by rw [← h,hswap]
    unfold kernelUnforcedDistinguished
    change (if hp : τ (b,a) ≠ (Fin.last n,a) then
      if hs : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) ∉ s then some ⟨⟨τ (b,a),hp⟩,hs⟩ else none
      else none) = some r
    have hp : τ (b,a) ≠ (Fin.last n,a) := he ▸ r.val.property
    rw [dite_eq_left hp]
    have hv : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) = r.val := Subtype.ext he
    have hs : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) ∉ s := hv ▸ r.property
    rw [dite_eq_left hs]
    exact congrArg some (Subtype.ext hv)

noncomputable def kernelUnforcedCenteredMoment (d : Fin W) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (r : KernelUnforcedSites s) :
    Matrix (KernelUnforcedSites s) (KernelUnforcedSites s) ℂ :=
  (kernelNormalizedCenteredMoment a d μ (kernelRetainedOutput a d r.val)).submatrix
    (fun j ↦ j.val.val) (fun j ↦ j.val.val)

noncomputable def kernelUnforcedBlockMean (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) (r : KernelUnforcedSites s) : ℂ :=
  kernelNormalizedRowMean a d z μ (b,a) r.val.val

noncomputable def kernelUnforcedSpreadMoment (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (r : KernelUnforcedSites s) :
    Matrix (KernelUnforcedSites s) (KernelUnforcedSites s) ℂ :=
  let b := kernelUnforcedBlock r
  let m := kernelUnforcedBlockMean d z μ s b
  kernelUnforcedCenteredMoment d μ s r +
    if (kernelUnforcedDistinguished d s b).isSome then
      (((Finset.univ.filter (fun j : KernelUnforcedSites s ↦ kernelUnforcedBlock j = b)).card : ℂ)⁻¹) •
        Matrix.vecMulVec m (star m) else 0

theorem kernelUnforcedSpreadMoment_posSemidef (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (r : KernelUnforcedSites s) :
    (kernelUnforcedSpreadMoment d z μ s r).PosSemidef := by
  unfold kernelUnforcedSpreadMoment kernelUnforcedCenteredMoment
  apply Matrix.PosSemidef.add ((kernelNormalizedCenteredMoment_posSemidef _ _ _ _).submatrix _)
  split
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)
  · exact Matrix.PosSemidef.zero

theorem kernelUnforcedCenteredMoment_eq_of_block_eq (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n)) (r t : KernelUnforcedSites s)
    (hb : kernelUnforcedBlock r = kernelUnforcedBlock t) :
    kernelUnforcedCenteredMoment d μ s r = kernelUnforcedCenteredMoment d μ s t := by
  let p := kernelRetainedOutput a d r.val
  let q := kernelRetainedOutput a d t.val
  have hpq : p.1=q.1 := (kernelRetainedOutput_block a d r.val).trans
    (hb.trans (kernelRetainedOutput_block a d t.val).symm)
  have hMass : 0 < openKernelNeighborMass (alignedVector a μ) p.1 := by
    refine lt_of_lt_of_le ?_ (blockMass_le_openKernelNeighborMass _ _)
    rw [blockMass_alignedVector a μ p.1 (hμ p.1).le]
    exact hμ p.1
  unfold kernelUnforcedCenteredMoment
  rw [kernelNormalizedCenteredMoment_eq_of_block_eq a d z μ p q
    (kernelRetainedOutput_ne_dropped a d r.val) (kernelRetainedOutput_ne_dropped a d t.val) hpq hMass]

theorem kernelUnforcedSpreadMoment_eq_of_block_eq (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n)) (r t : KernelUnforcedSites s)
    (hb : kernelUnforcedBlock r = kernelUnforcedBlock t) :
    kernelUnforcedSpreadMoment d z μ s r = kernelUnforcedSpreadMoment d z μ s t := by
  unfold kernelUnforcedSpreadMoment
  rw [kernelUnforcedCenteredMoment_eq_of_block_eq d z μ hμ s r t hb,hb]

/-- The surviving distinguished contribution may be spread equally
within its block before assigning the amplitude columns. -/
theorem determinantMoment_kernelRetainedUnforced_spread (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n)) :
    determinantMoment (fun j : KernelUnforcedSites s ↦
          (kernelRetainedUnforcedMoment a d z μ j.val).submatrix Subtype.val Subtype.val) =
      determinantMoment (kernelUnforcedSpreadMoment d z μ s) := by
  let m := kernelUnforcedBlockMean d z μ s
  have hSelect (r : KernelUnforcedSites s) :
      kernelUnforcedDistinguished d s (kernelUnforcedBlock r) = some r ↔ (kernelRetainedOutput a d r.val).2=a := by
    rw [kernelUnforcedDistinguished_eq_some_iff]
    exact ⟨congrArg Prod.snd,fun h ↦ Prod.ext (kernelRetainedOutput_block a d r.val) h⟩
  have hMask (r : KernelUnforcedSites s) :
      (kernelRetainedUnforcedMoment a d z μ r.val).submatrix Subtype.val Subtype.val =
      kernelUnforcedCenteredMoment d μ s r +
        if kernelUnforcedDistinguished d s (kernelUnforcedBlock r)=some r then
          Matrix.vecMulVec (m (kernelUnforcedBlock r)) (star (m (kernelUnforcedBlock r))) else 0 := by
    have ht : (kernelRetainedOutput a d r.val).1 = kernelUnforcedBlock r := kernelRetainedOutput_block a d r.val
    ext c e
    by_cases h : (kernelRetainedOutput a d r.val).2=a
    · have hT : kernelRetainedOutput a d r.val=(kernelUnforcedBlock r,a) := Prod.ext ht h
      simp only [kernelRetainedUnforcedMoment, kernelUnforcedCenteredMoment, Matrix.submatrix_apply,
        Matrix.add_apply, ite_eq_left h, ite_eq_left (hSelect r |>.mpr h), Matrix.vecMulVec_apply,
        Function.comp_apply, Pi.star_apply]
      rw [hT]
      rfl
    · have hn : kernelUnforcedDistinguished d s (kernelUnforcedBlock r) ≠ some r :=
        fun h' ↦ h ((hSelect r).mp h')
      simp [kernelRetainedUnforcedMoment,kernelUnforcedCenteredMoment,h,hn]
  have hcenter (b r : _) (h : kernelUnforcedDistinguished d s b = some r) : kernelUnforcedBlock r = b := by
    have hp := (kernelUnforcedDistinguished_eq_some_iff d s b r).mp h
    exact (kernelRetainedOutput_block a d r.val).symm.trans (congrArg Prod.fst hp)
  have hM := kernelUnforcedCenteredMoment_eq_of_block_eq d z μ hμ s
  simp_rw [hMask]
  exact determinantMoment_spread_optionalBlockMeans _ _ _ hcenter hM m (fun b ↦ star (m b))

end NHBandPoisson
