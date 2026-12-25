module

public import NHBandPoisson.OpenKernelBondColumns

/-! Identify the outward vertex of an assigned bond and the sign of its
entry in the cumulative amplitude basis. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def pathBondOutwardVertex (b : Fin (n+1)) (e : Fin n) : Fin (n+1) :=
  if b=e.succ then e.castSucc else e.succ

def pathBondLocalSign (b : Fin (n+1)) (e : Fin n) : ℝ := if b=e.succ then 1 else -1

theorem pathBond_castSucc_ne_succ (e : Fin n) : e.castSucc ≠ e.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc,Fin.val_succ] at hv
  omega

theorem pathBondOutwardVertex_ne (b : Fin (n+1)) (e : Fin n) : pathBondOutwardVertex b e ≠ b := by
  unfold pathBondOutwardVertex
  split
  · rename_i h
    rw [h]
    exact pathBond_castSucc_ne_succ e
  · rename_i h
    exact Ne.symm h

theorem pathBondOutwardVertex_adjacent (b : Fin (n+1)) (e : Fin n) (h : PathIncident b e) :
    OpenAdjacent b (pathBondOutwardVertex b e) := by
  rcases h with hr | hl
  · subst b
    rw [pathBondOutwardVertex,ite_eq_right (pathBond_castSucc_ne_succ e)]
    exact Or.inr (Or.inl rfl)
  · subst b
    rw [pathBondOutwardVertex,ite_eq_left rfl]
    exact Or.inr (Or.inr rfl)

theorem pathBondOutwardVertex_injective_of_incident (b : Fin (n+1)) (e f : Fin n)
    (he : PathIncident b e) (hf : PathIncident b f)
    (h : pathBondOutwardVertex b e = pathBondOutwardVertex b f) : e=f := by
  rcases he with he | he <;> rcases hf with hf | hf
  · have hv := congrArg (fun j : Fin (n+1) ↦ j.val) (he.symm.trans hf)
    exact Fin.ext hv
  · have hne : b ≠ e.succ := fun hh ↦ pathBond_castSucc_ne_succ e (he.symm.trans hh)
    rw [pathBondOutwardVertex,pathBondOutwardVertex,ite_eq_right hne,ite_eq_left hf] at h
    have h₁ := congrArg Fin.val (he.symm.trans hf)
    have h₂ := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have hne : b ≠ f.succ := fun hh ↦ pathBond_castSucc_ne_succ f (hf.symm.trans hh)
    rw [pathBondOutwardVertex,pathBondOutwardVertex,ite_eq_left he,ite_eq_right hne] at h
    have h₁ := congrArg Fin.val (he.symm.trans hf)
    have h₂ := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · apply Fin.ext
    have h' := congrArg Fin.val (he.symm.trans hf)
    simp only [Fin.val_succ] at h'
    omega

theorem norm_pathBondLocalSign_complex (b : Fin (n+1)) (e : Fin n) :
    ‖(pathBondLocalSign b e : ℂ)‖ = 1 := by
  unfold pathBondLocalSign
  split <;> simp

theorem openPathColumnSource_bond_of_incident (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) (e : Fin n) (h : PathIncident r.1 e) :
    openPathColumnSource a μ r (e.castSucc,a) = some ((pathBondOutwardVertex r.1 e,a),
      pathBondLocalSign r.1 e * Real.sqrt (3*W) * Real.sqrt (μ (pathBondOutwardVertex r.1 e))) := by
  rw [openPathColumnSource_edge]
  by_cases hr : r.1=e.succ
  · simp [hr,pathBondOutwardVertex,pathBondLocalSign]
  · have hl : r.1=e.castSucc := h.resolve_right hr
    simp [hl,pathBondOutwardVertex,pathBondLocalSign,pathBond_castSucc_ne_succ]

theorem kernelUnforcedDistinguished_isSome_iff (d : Fin W) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (b : Fin (n+1)) :
    (kernelUnforcedDistinguished d s b).isSome ↔ (b,a) ≠ (Fin.last n,d) := by
  let p : Site W (n+1) := Equiv.swap (Fin.last n,a) (Fin.last n,d) (b,a)
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    have hT := (kernelUnforcedDistinguished_eq_some_iff d s b r).mp hr
    rw [← hT]
    exact kernelRetainedOutput_ne_dropped a d r.val
  · intro h
    have hp : p ≠ (Fin.last n,a) := by
      intro he
      apply h
      apply (Equiv.swap ((Fin.last n,a) : Site W (n+1)) (Fin.last n,d)).injective
      simpa [p] using he
    let r : KernelRetainedSites a n := ⟨p,hp⟩
    have hT : kernelRetainedOutput a d r = (b,a) := Equiv.swap_apply_self _ _ _
    have hr : r ∉ s := by
      intro hr
      have hF := (Finset.mem_filter.mp (hs hr : r ∈ (kernelForcedCoordinates a d n))).2
      exact hF (congrArg Prod.snd hT)
    exact Option.isSome_iff_exists.mpr ⟨⟨r,hr⟩,
      (kernelUnforcedDistinguished_eq_some_iff d s b ⟨r,hr⟩).mpr hT⟩

end NHBandPoisson
