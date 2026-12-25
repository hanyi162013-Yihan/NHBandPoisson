module

public import NHBandPoisson.OpenKernelSpreadMeans
public import NHBandPoisson.PathDeterminantAssignments

/-! Identify the surviving amplitude columns with the edges of the path. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def kernelUnforcedAmplitudeColumns (s : Finset (KernelRetainedSites a n)) : Finset (KernelUnforcedSites s) :=
  Finset.univ.filter (fun j ↦ j.val.val.2=a)

@[simp] theorem mem_kernelUnforcedAmplitudeColumns (s : Finset (KernelRetainedSites a n)) (j : KernelUnforcedSites s) :
    j ∈ kernelUnforcedAmplitudeColumns s ↔ j.val.val.2=a := by
  simp [kernelUnforcedAmplitudeColumns]

theorem pathBond_castSucc_ne_last (e : Fin n) : e.castSucc ≠ Fin.last n := by
  intro h
  have hi : e.val=n := congrArg Fin.val h
  exact e.isLt.ne hi

theorem pathBond_val_lt_of_ne_last (b : Fin (n+1)) (hb : b ≠ Fin.last n) : b.val < n := by
  have := b.isLt
  by_contra! h
  exact hb (Fin.ext (by simp; omega))

/-- Every path bond labels exactly one free amplitude column. No forced
transverse selection deletes such a column. -/
def kernelUnforcedBondColumn (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (e : Fin n) : KernelUnforcedSites s :=
  let p : KernelRetainedSites a n := ⟨(e.castSucc,a),fun h ↦ pathBond_castSucc_ne_last e (congrArg Prod.fst h)⟩
  ⟨p,fun h ↦ ((mem_kernelForcedCoordinates a d p).mp (hs h)).1 rfl⟩

@[simp] theorem kernelUnforcedBondColumn_site (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (e : Fin n) :
    (kernelUnforcedBondColumn d s hs e).val.val = (e.castSucc,a) := rfl

/-- Bijection between ordinary path edges and the surviving amplitude
column labels after the terminal anchor and forced coordinates are removed. -/
def kernelUnforcedBondColumnEquiv (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) :
    Fin n ≃ {j : KernelUnforcedSites s // j ∈ kernelUnforcedAmplitudeColumns s} where
  toFun e := ⟨kernelUnforcedBondColumn d s hs e, (mem_kernelUnforcedAmplitudeColumns s _).mpr rfl⟩
  invFun j := ⟨j.val.val.val.1.val, pathBond_val_lt_of_ne_last j.val.val.val.1 (fun h ↦
    j.val.val.property (Prod.ext h ((mem_kernelUnforcedAmplitudeColumns s _).mp j.property)))⟩
  left_inv _ := rfl
  right_inv j := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext rfl) ((mem_kernelUnforcedAmplitudeColumns s _).mp j.property).symm

theorem card_kernelUnforcedAmplitudeColumns (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) : (kernelUnforcedAmplitudeColumns s).card = n := by
  have h := Fintype.card_congr (kernelUnforcedBondColumnEquiv d s hs)
  simpa only [Fintype.card_coe,Fintype.card_fin] using h.symm

theorem openPathColumnSource_bond_eq_none (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) (e : Fin n) (hr : ¬PathIncident r.1 e) :
    openPathColumnSource a μ r (e.castSucc,a) = none := by
  rw [openPathColumnSource_edge,ite_eq_right (fun h ↦ hr (.inr h)),ite_eq_right (fun h ↦ hr (.inl h))]

theorem openPathColumnSource_bond_source (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) (e : Fin n) {j : Site W (n+1)} {t : ℝ}
    (h : openPathColumnSource a μ r (e.castSucc,a) = some (j,t)) : j.2=a := by
  rw [openPathColumnSource_edge] at h
  split at h
  · exact (congrArg (fun (p : Site W (n+1) × ℝ) ↦ p.1.2) (Option.some.inj h)).symm
  · split at h
    · exact (congrArg (fun (p : Site W (n+1) × ℝ) ↦ p.1.2) (Option.some.inj h)).symm
    · simp at h

end NHBandPoisson
