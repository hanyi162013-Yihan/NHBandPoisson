module

public import NHBandPoisson.OpenKernelNormalizedNoise

/-! Expand the actual normalized determinant by the retained forced
transverse diagonal labels. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

abbrev KernelRetainedSites (a : Fin W) (n : ℕ) :=
  DeletedSite ((Fin.last n,a) : Site W (n+1))

def kernelRetainedOutput (a d : Fin W) (r : KernelRetainedSites a n) : Site W (n+1) :=
  Equiv.swap (Fin.last n,a) (Fin.last n,d) r.val

theorem kernelRetainedOutput_ne_dropped (a d : Fin W) (r : KernelRetainedSites a n) :
    kernelRetainedOutput a d r ≠ (Fin.last n,d) := by
  intro h
  have e : Equiv.swap (Fin.last n,a) (Fin.last n,d) r.val =
      Equiv.swap (Fin.last n,a) (Fin.last n,d) (Fin.last n,a) := by simpa [kernelRetainedOutput] using h
  exact r.property ((Equiv.swap (Fin.last n,a) (Fin.last n,d)).injective e)

theorem kernelRetainedOutput_eq_of_transverse (a d : Fin W) (r : KernelRetainedSites a n)
    (h : (kernelRetainedOutput a d r).2 ≠ a) : kernelRetainedOutput a d r = r.val := by
  by_cases hr : r.val=(Fin.last n,d)
  · have he : kernelRetainedOutput a d r = (Fin.last n,a) := by
      simp [kernelRetainedOutput,hr]
    exact False.elim (h (congrArg Prod.snd he))
  · exact Equiv.swap_apply_of_ne_of_ne r.property hr

theorem kernelRetainedOutput_block (a d : Fin W) (r : KernelRetainedSites a n) :
    (kernelRetainedOutput a d r).1 = r.val.1 := by
  by_cases hr : r.val=(Fin.last n,d)
  · simp [kernelRetainedOutput,hr]
  · rw [kernelRetainedOutput,Equiv.swap_apply_of_ne_of_ne r.property hr]

def kernelForcedCoordinates (a d : Fin W) (n : ℕ) : Finset (KernelRetainedSites a n) :=
  Finset.univ.filter (fun r ↦ (kernelRetainedOutput a d r).2 ≠ a)

theorem mem_kernelForcedCoordinates (a d : Fin W) (r : KernelRetainedSites a n) :
    r ∈ kernelForcedCoordinates a d n ↔ r.val.2 ≠ a ∧ r.val ≠ (Fin.last n,d) := by
  simp only [kernelForcedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : r.val=(Fin.last n,d)
  · simp [kernelRetainedOutput,h]
  · simp [kernelRetainedOutput,Equiv.swap_apply_of_ne_of_ne r.property h,h]

noncomputable def kernelRetainedUnforcedMoment (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r : KernelRetainedSites a n) : Matrix (KernelRetainedSites a n) (KernelRetainedSites a n) ℂ :=
  let t := kernelRetainedOutput a d r
  let m : KernelRetainedSites a n → ℂ := kernelNormalizedRowMean a d z μ t ∘ Subtype.val
  (kernelNormalizedCenteredMoment a d μ t).submatrix Subtype.val Subtype.val +
    if t.2=a then Matrix.vecMulVec m (star m) else 0

theorem kernelRetainedUnforcedMoment_posSemidef (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r : KernelRetainedSites a n) :
    (kernelRetainedUnforcedMoment a d z μ r).PosSemidef := by
  unfold kernelRetainedUnforcedMoment
  apply Matrix.PosSemidef.add ((kernelNormalizedCenteredMoment_posSemidef _ _ _ _).submatrix _)
  split
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · exact Matrix.PosSemidef.zero

noncomputable def kernelForcedDiagonalWeight (W : ℕ) (z : ℂ) : ℂ :=
  (3*(W : ℂ))*((‖z‖^2 : ℝ) : ℂ)

theorem kernelNormalizedRetainedMoments_eq_unforced_add_coordinate (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r : KernelRetainedSites a n) :
    kernelNormalizedRetainedMoments a d z μ r = kernelRetainedUnforcedMoment a d z μ r +
      if r ∈ kernelForcedCoordinates a d n then coordinateMoment r (kernelForcedDiagonalWeight W z) else 0 := by
  let t := kernelRetainedOutput a d r
  let m : KernelRetainedSites a n → ℂ := kernelNormalizedRowMean a d z μ t ∘ Subtype.val
  let C : Matrix (KernelRetainedSites a n) (KernelRetainedSites a n) ℂ :=
    (kernelNormalizedCenteredMoment a d μ t).submatrix Subtype.val Subtype.val
  have hT : t ≠ (Fin.last n,d) := kernelRetainedOutput_ne_dropped a d r
  have hMem : r ∈ kernelForcedCoordinates a d n ↔ t.2 ≠ a := by simp [kernelForcedCoordinates,t]
  change (kernelNormalizedRowSecondMoment a d z μ t).submatrix Subtype.val Subtype.val =
    (C + (if t.2=a then Matrix.vecMulVec m (star m) else 0)) + _
  rw [kernelNormalizedRowSecondMoment_eq_centered_add_mean, Matrix.submatrix_add]
  change C + Matrix.vecMulVec m (star m) = _
  by_cases ha : t.2=a
  · rw [ite_eq_left ha,ite_eq_right (fun h ↦ (hMem.mp h) ha),add_zero]
  · rw [ite_eq_right ha,ite_eq_left (hMem.mpr ha),add_zero]
    congr 1
    have ht : t=r.val := kernelRetainedOutput_eq_of_transverse a d r ha
    have hm (c : KernelRetainedSites a n) : m c =
        if c=r then -((Real.sqrt (3*W) : ℂ)*z) else 0 := by
      change kernelNormalizedRowMean a d z μ t c.val = _
      rw [kernelNormalizedRowMean_transverse_row_free a d z μ t c.val hT ha c.property,ht]
      by_cases h : c=r
      · subst c
        simp
      · have hn : r.val ≠ c.val := fun he ↦ h (Subtype.ext he.symm)
        simp [h,hn]
    have hsq : (-((Real.sqrt (3*W) : ℂ)*z)) * conj (-((Real.sqrt (3*W) : ℂ)*z)) =
        kernelForcedDiagonalWeight W z := by
      rw [Complex.mul_conj',← Complex.ofReal_pow,norm_neg,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Real.sq_sqrt (by positivity)]
      simp only [kernelForcedDiagonalWeight,Complex.ofReal_mul,Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
    ext c e
    simp only [Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,hm,coordinateMoment,Matrix.of_apply]
    by_cases hc : c=r
    · by_cases he : e=r
      · rw [ite_eq_left hc,ite_eq_left he,ite_eq_left ⟨hc,he⟩]
        exact hsq
      · simp [he]
    · simp [hc]

/-- The first exact expansion is over the allowed forced transverse
labels, with their rows and matching columns deleted. -/
theorem determinantMoment_kernelNormalizedRetained_forced (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) :
    determinantMoment (kernelNormalizedRetainedMoments a d z μ) =
      ∑ s ∈ (kernelForcedCoordinates a d n).powerset, kernelForcedDiagonalWeight W z ^ s.card *
        determinantMoment (fun j : {i : KernelRetainedSites a n // i ∉ s} ↦
          (kernelRetainedUnforcedMoment a d z μ j.val).submatrix Subtype.val Subtype.val) := by
  simp only [← Finset.prod_const]
  rw [show kernelNormalizedRetainedMoments a d z μ = _ from funext
    (kernelNormalizedRetainedMoments_eq_unforced_add_coordinate a d z μ)]
  exact determinantMoment_add_forcedCoordinates _ _ _

end NHBandPoisson
