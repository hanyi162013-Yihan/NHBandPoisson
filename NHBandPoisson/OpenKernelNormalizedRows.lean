module

public import NHBandPoisson.OpenKernelNormalizedGibbsLaw
public import NHBandPoisson.OpenKernelOutwardMoments
public import NHBandPoisson.DeterminantAnchor

/-! Each normalized path column selects at most one entry of a given row.
Free amplitude columns select the outward entry at their incident endpoint. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

/-- The source and real weight of a column of the normalized row. -/
noncomputable def openPathColumnSource (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r c : Site W (n+1)) : Option (Site W (n+1) × ℝ) :=
  if hc : c.2=a ∧ c.1≠Fin.last n then
    let e : Fin n := ⟨c.1.val, by
      have := c.1.isLt
      have h := hc.2
      by_contra! hn
      apply h
      exact Fin.ext (by simp; omega)⟩
    if r.1=e.succ then some ((e.castSucc,a), Real.sqrt (3 * W) * Real.sqrt (μ e.castSucc))
    else if r.1=e.castSucc then some ((e.succ,a), -(Real.sqrt (3 * W) * Real.sqrt (μ e.succ)))
    else none
  else if c=(Fin.last n,a) then some (c,1) else some (c,Real.sqrt (3 * W))

noncomputable def openPathSelectColumn (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r c : Site W (n+1)) (f : Site W (n+1) → ℂ) : ℂ :=
  match openPathColumnSource a μ r c with
  | none => 0
  | some (j,s) => (s : ℂ) * f j

theorem openPathColumnSource_edge (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) (e : Fin n) :
    openPathColumnSource a μ r (e.castSucc,a) =
      if r.1=e.succ then some ((e.castSucc,a), Real.sqrt (3 * W) * Real.sqrt (μ e.castSucc))
      else if r.1=e.castSucc then some ((e.succ,a), -(Real.sqrt (3 * W) * Real.sqrt (μ e.succ)))
      else none := by
  have he : e.castSucc ≠ Fin.last n := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_last] at hh
    exact e.isLt.ne hh
  simp [openPathColumnSource,he]

theorem openPathColumnSource_transverse (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r c : Site W (n+1)) (hc : c.2 ≠ a) :
    openPathColumnSource a μ r c = some (c,Real.sqrt (3 * W)) := by
  have hn : c ≠ (Fin.last n,a) := fun h ↦ hc (congrArg Prod.snd h)
  simp [openPathColumnSource,hc,hn]

theorem openPathColumnSource_anchor (a : Fin W) (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) :
    openPathColumnSource a μ r (Fin.last n,a) = some ((Fin.last n,a),1) := by
  simp [openPathColumnSource]

/-- On a retained row, the normalized matrix product is the indicated
weighted outward entry or the unchanged transverse entry. -/
theorem mul_openPath_normalized_eq_select (R : BandMatrix W (n+1))
    (a : Fin W) (μ : Fin (n+1) → ℝ) (hR : R *ᵥ alignedVector a μ = 0)
    (hS : ∀ r j, ¬OpenAdjacent r.1 j.1 → R r j = 0) (r c : Site W (n+1)) :
    (R * openPathAmplitudeBasis a μ * openKernelStandardize a : BandMatrix W (n+1)) r c =
      openPathSelectColumn a μ r c (R r) := by
  have he (c : Site W (n+1)) :
      (R * openPathAmplitudeBasis a μ * openKernelStandardize a : BandMatrix W (n+1)) r c =
        (R * openPathAmplitudeBasis a μ) r c *
          if c=(Fin.last n,a) then 1 else (Real.sqrt (3*W) : ℂ) := by
    unfold openKernelStandardize
    exact Matrix.mul_diagonal _ _ _ _
  rw [he c]
  by_cases ha : c.2=a
  · by_cases hb : c.1=Fin.last n
    · have h : c=(Fin.last n,a) := Prod.ext hb ha
      subst c
      rw [mul_openPathAmplitudeBasis_unchanged R a μ r (Fin.last n,a) (by simp),ite_eq_left rfl,mul_one]
      simp [openPathSelectColumn,openPathColumnSource_anchor]
    · obtain ⟨b,j⟩ := c
      change j=a at ha
      subst j
      let e : Fin n := ⟨b.val, by
        have := b.isLt
        by_contra! hn
        exact hb (Fin.ext (by simp; omega))⟩
      have hb' : e.castSucc=b := Fin.ext rfl
      rw [← hb', mul_openPathAmplitudeBasis_edge_eq_incident R a μ hR hS]
      have h : (e.castSucc,a) ≠ (Fin.last n,a) := fun h ↦ hb (hb' ▸ congrArg Prod.fst h)
      simp only [ite_eq_right h,openPathSelectColumn,openPathColumnSource_edge]
      split_ifs <;> push_cast <;> ring
  · have hn : c ≠ (Fin.last n,a) := fun h ↦ ha (congrArg Prod.snd h)
    rw [mul_openPathAmplitudeBasis_unchanged R a μ r c (by simp [ha]), ite_eq_right hn]
    simp [openPathSelectColumn,openPathColumnSource_transverse,ha,mul_comm]

theorem openPathSelectColumn_anchorVector (a d : Fin W) (μ : Fin (n+1) → ℝ)
    (c : Site W (n+1)) :
    openPathSelectColumn a μ (Fin.last n,d) c (Pi.single (Fin.last n,a) 1) =
      (Pi.single (Fin.last n,a) (1 : ℂ) : BandVector W (n+1)) c := by
  by_cases ha : c.2=a
  · by_cases hb : c.1=Fin.last n
    · have h : c=(Fin.last n,a) := Prod.ext hb ha
      subst c
      simp [openPathSelectColumn,openPathColumnSource_anchor]
    · obtain ⟨b,j⟩ := c
      change j=a at ha
      subst j
      let e : Fin n := ⟨b.val, by
        have := b.isLt
        by_contra! hn
        exact hb (Fin.ext (by simp; omega))⟩
      have hb' : e.castSucc=b := Fin.ext rfl
      have h : (e.castSucc,a) ≠ (Fin.last n,a) := fun h ↦ hb (hb' ▸ congrArg Prod.fst h)
      have hbr : Fin.last n ≠ e.castSucc := fun hh ↦ h (Prod.ext hh.symm rfl)
      rw [← hb']
      have hp : (Pi.single (Fin.last n,a) (1 : ℂ) : BandVector W (n+1)) (e.castSucc,a) = 0 :=
        Pi.single_eq_of_ne h _
      simp only [openPathSelectColumn,openPathColumnSource_edge,ite_eq_right hbr,hp]
      by_cases hLast : Fin.last n=e.succ
      · rw [ite_eq_left hLast]
        simp
      · simp [hLast]
  · have hn : c ≠ (Fin.last n,a) := fun h ↦ ha (congrArg Prod.snd h)
    simp [openPathSelectColumn,openPathColumnSource_transverse,ha,Pi.single_eq_of_ne hn]

noncomputable def kernelNormalizedAffineRow (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) (y : OpenKernelActive r → ℂ) (c : Site W (n+1)) : ℂ :=
  openPathSelectColumn a μ r c
    (kernelCofactorAffineRow z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r y)

/-- The normalized cofactor rows are still affine functions of disjoint
independent Gaussian input rows. -/
theorem normalizedOpenCofactor_eq_affineRows (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (y : OpenKernelRows W (n+1)) :
    let R := openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix (assembleOpenKernelRowsFull y) z)
    (R * openPathAmplitudeBasis a μ * openKernelStandardize a).updateRow (Fin.last n,d)
      (Pi.single (Fin.last n,a) 1) = Matrix.of (fun r ↦ kernelNormalizedAffineRow a d z μ r (y r)) := by
  let v := alignedVector a μ
  let A := shiftedBandMatrix (assembleOpenKernelRowsFull y) z
  let R := openKernelFullResidual v A
  let i : Site W (n+1) := (Fin.last n,a)
  let j : Site W (n+1) := (Fin.last n,d)
  let p : BandVector W (n+1) := Pi.single i 1
  have hA (r c : Site W (n+1)) (h : ¬OpenAdjacent r.1 c.1) : A r c = 0 := by
    have hn : r ≠ c := fun e ↦ h (Or.inl (congrArg Prod.fst e))
    simp [A,shiftedBandMatrix,assembleOpenKernelRowsFull,h,hn]
  have hR : R *ᵥ alignedVector a μ = 0 := by
    apply openKernelFullResidual_mulVec_eq_zero _ _ hA
    intro b
    have hb : OpenAdjacent b ((b,a) : Site W (n+1)).1 := Or.inl rfl
    have hnorm : ‖openKernelInput v b (b,a)‖^2 = μ b := by
      simp only [openKernelInput,ite_eq_left hb,v,alignedVector,Pi.single_eq_same,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hμ b).le]
    apply (hμ b).trans_le
    rw [← hnorm]
    exact Finset.single_le_sum (f := fun c : Site W (n+1) ↦ ‖openKernelInput v b c‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (b,a))
  have hraw : R.updateRow j p = Matrix.of (fun r ↦ kernelCofactorAffineRow z v i j r (y r)) :=
    openKernelFullResidual_updateRow_eq_affine z v i j y
  change (R * openPathAmplitudeBasis a μ * openKernelStandardize a).updateRow j p = _
  ext r c
  change (_ : BandMatrix W (n+1)).updateRow j p r c =
    openPathSelectColumn a μ r c (kernelCofactorAffineRow z v i j r (y r))
  have hr (b : Site W (n+1)) :
      (R.updateRow j p) r b = kernelCofactorAffineRow z v i j r (y r) b :=
    congrArg (fun B : BandMatrix W (n+1) ↦ B r b) hraw
  have he : kernelCofactorAffineRow z v i j r (y r) = (R.updateRow j p) r :=
    funext fun b ↦ (hr b).symm
  rw [he]
  by_cases hd : r=j
  · subst r
    rw [Matrix.updateRow_self,Matrix.updateRow_self]
    exact (openPathSelectColumn_anchorVector a d μ c).symm
  · rw [Matrix.updateRow_ne hd,Matrix.updateRow_ne hd]
    exact mul_openPath_normalized_eq_select R a μ hR (fun r c h ↦
      openKernelFullResidual_off_support v A (hA r c h) h) r c

end NHBandPoisson
