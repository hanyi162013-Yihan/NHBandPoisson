module

public import NHBandPoisson.GrowingDensityRootGroupedCofactor

/-! Forced transverse labels can be expanded and deleted for a cofactor
whose removed row is in any block. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def growingDensityRootForcedCoordinates (a : Fin W) (d : Site W (n+1)) :
    Finset (KernelRetainedSites a n) :=
  Finset.univ.filter (fun i ↦ i.val.2≠a ∧ i.val≠d)

theorem openCofactorRetainedOutput_eq_of_transverse (a : Fin W) (d : Site W (n+1))
    (i : KernelRetainedSites a n) (hi : (openCofactorRetainedOutput a d i).2≠a) :
    openCofactorRetainedOutput a d i=i.val := by
  by_cases hd : i.val=d
  · have hEq : openCofactorRetainedOutput a d i=(Fin.last n,a) := by
      simp [openCofactorRetainedOutput,hd]
    exact False.elim (hi (congrArg Prod.snd hEq))
  · exact Equiv.swap_apply_of_ne_of_ne i.property hd

theorem mem_growingDensityRootForcedCoordinates (a : Fin W) (d : Site W (n+1))
    (i : KernelRetainedSites a n) :
    i∈growingDensityRootForcedCoordinates a d ↔ (openCofactorRetainedOutput a d i).2≠a := by
  simp only [growingDensityRootForcedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hTrans,hDrop⟩
    unfold openCofactorRetainedOutput
    rw [Equiv.swap_apply_of_ne_of_ne i.property hDrop]
    exact hTrans
  · intro h
    have he := openCofactorRetainedOutput_eq_of_transverse a d i h
    exact ⟨he ▸ h,he ▸ openCofactorRetainedOutput_ne a d i⟩

def growingDensityRootUnforcedTransverse (a : Fin W) (d : Site W (n+1))
    (i : KernelRetainedSites a n) : Matrix (KernelRetainedSites a n) (KernelRetainedSites a n) ℂ :=
  Matrix.diagonal fun j ↦ if j.val.2≠a ∧ OpenAdjacent (openCofactorRetainedOutput a d i).1 j.val.1
    then 1 else 0

def growingDensityRootUnforcedMoment (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (i : KernelRetainedSites a n) :
    Matrix (KernelRetainedSites a n) (KernelRetainedSites a n) ℂ :=
  openCofactorAmplitudeMoment a d z μ i+growingDensityRootUnforcedTransverse a d i

theorem openCofactorTransverseMoment_eq_rootUnforced_add (a : Fin W) (d : Site W (n+1))
    (z : ℂ) (i : KernelRetainedSites a n) :
    openCofactorTransverseMoment a d z i=growingDensityRootUnforcedTransverse a d i+
      if i∈growingDensityRootForcedCoordinates a d then coordinateMoment i (kernelForcedDiagonalWeight W z)
      else 0 := by
  let t := openCofactorRetainedOutput a d i
  classical
  ext j k
  by_cases hjk : j=k
  · subst k
    by_cases ht : t=j.val
    · by_cases ha : j.val.2=a
      · have hn : i∉growingDensityRootForcedCoordinates a d :=
          fun hm ↦ (mem_growingDensityRootForcedCoordinates a d i).mp hm
            ((congrArg Prod.snd ht).trans ha)
        simp [openCofactorTransverseMoment,growingDensityRootUnforcedTransverse,ha,hn]
      · have hSecond : t.2≠a := ht ▸ ha
        have hm := (mem_growingDensityRootForcedCoordinates a d i).mpr hSecond
        have hEq : i=j := Subtype.ext ((openCofactorRetainedOutput_eq_of_transverse a d i hSecond).symm.trans ht)
        subst j
        simp [openCofactorTransverseMoment,growingDensityRootUnforcedTransverse,ha,hm,ht,
          coordinateMoment,t,kernelForcedDiagonalWeight,Complex.ofReal_mul,Complex.ofReal_natCast]
    · by_cases hF : i∈growingDensityRootForcedCoordinates a d
      · have hSecond := (mem_growingDensityRootForcedCoordinates a d i).mp hF
        have hEq : j≠i := fun he ↦ ht (he.symm ▸ openCofactorRetainedOutput_eq_of_transverse a d i hSecond)
        by_cases ha : j.val.2=a <;>
          simp [openCofactorTransverseMoment,growingDensityRootUnforcedTransverse,ha,ht,hF,hEq,coordinateMoment,t]
      · by_cases ha : j.val.2=a <;>
          simp [openCofactorTransverseMoment,growingDensityRootUnforcedTransverse,ha,ht,hF,t]
  · have hne : ¬(j=i ∧ k=i) := fun h ↦ hjk (h.1.trans h.2.symm)
    by_cases hF : i∈growingDensityRootForcedCoordinates a d <;>
      simp [openCofactorTransverseMoment,growingDensityRootUnforcedTransverse,hjk,
        hF,coordinateMoment,hne]

theorem determinantMoment_openArbitraryRetained_forced (hW : 0<W) (a : Fin W)
    (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b) :
    determinantMoment (openArbitraryRetainedMoments a d z μ)=
      ∑ s ∈ (growingDensityRootForcedCoordinates a d).powerset, kernelForcedDiagonalWeight W z^s.card*
        determinantMoment (fun j : {i : KernelRetainedSites a n // i∉s} ↦
          (growingDensityRootUnforcedMoment a d z μ j.val).submatrix Subtype.val Subtype.val) := by
  simp only [← Finset.prod_const]
  rw [show openArbitraryRetainedMoments a d z μ=fun i ↦ growingDensityRootUnforcedMoment a d z μ i+
      if i∈growingDensityRootForcedCoordinates a d then coordinateMoment i (kernelForcedDiagonalWeight W z)
        else 0 by
    funext i
    rw [openArbitraryRetainedMoments_eq_split hW a d z μ hμ,
      openCofactorTransverseMoment_eq_rootUnforced_add,growingDensityRootUnforcedMoment,add_assoc]]
  exact determinantMoment_add_forcedCoordinates _ _ _

end NHBandPoisson
