module

public import NHBandPoisson.OpenKernelOutwardBonds
public import NHBandPoisson.OpenKernelPathPotential

/-! Relate the masked three-slot formulas to actual open-path neighbors. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def pathBondOutwardSlot (b : Fin (n+1)) (e : Fin n) : Fin 3 := if b=e.succ then 0 else 2

theorem pathBondOutwardSlot_ne_center (b : Fin (n+1)) (e : Fin n) : pathBondOutwardSlot b e ≠ 1 := by
  unfold pathBondOutwardSlot
  split <;> decide

theorem pathBondOutwardSlot_mem (b : Fin (n+1)) (e : Fin n) (he : PathIncident b e) :
    pathBondOutwardSlot b e ∈ openPathSlots b := by
  rcases he with he | he
  · subst b
    simp [pathBondOutwardSlot,pathBond_castSucc_ne_succ,openPathSlots,e.isLt]
  · subst b
    simp [pathBondOutwardSlot,openPathSlots]

theorem pathBondOutwardSlot_injective_of_incident (b : Fin (n+1)) (e f : Fin n)
    (he : PathIncident b e) (hf : PathIncident b f)
    (h : pathBondOutwardSlot b e = pathBondOutwardSlot b f) : e=f := by
  rcases he with he | he <;> rcases hf with hf | hf
  · have h' := congrArg (fun b : Fin (n+1) ↦ b.val) (he.symm.trans hf)
    exact Fin.ext h'
  · simp [pathBondOutwardSlot,hf] at h
    exact h.symm
  · simp [pathBondOutwardSlot,he] at h
    exact h
  · apply Fin.ext
    have h' := congrArg (fun b : Fin (n+1) ↦ b.val) (he.symm.trans hf)
    simp only [Fin.val_succ] at h'
    omega

private theorem sum_incident_of_injective (f : Fin n → Fin (n+1)) (hf : Function.Injective f)
    (g : Fin n → ℝ) (b : Fin (n+1)) (e : Fin n) (he : f e=b) :
    ∑ i : Fin n, (if f i=b then g i else 0) = g e := by
  rw [← he]
  simp only [hf.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem openPathIncidentLog_succ (y : Fin n → ℝ) (e : Fin n) :
    openPathIncidentLog Fin.succ y e.succ = y e :=
  sum_incident_of_injective Fin.succ (Fin.succ_injective n) y _ e rfl

theorem openPathIncidentLog_castSucc (y : Fin n → ℝ) (e : Fin n) :
    openPathIncidentLog Fin.castSucc y e.castSucc = y e :=
  sum_incident_of_injective Fin.castSucc (Fin.castSucc_injective n) y _ e rfl

noncomputable def openPathMaskedShare (y : Fin n → ℝ) (b : Fin (n+1)) (j : Fin 3) : ℝ :=
  maskedLocalShare (openPathSlots b) (openPathIncidentLog Fin.succ y b)
    (openPathIncidentLog Fin.castSucc y b) j

theorem sum_maskedShareNumerator_openPath (y : Fin n → ℝ) (b : Fin (n+1)) :
    (∑ j : Fin 3, maskedShareNumerator (openPathSlots b) (openPathIncidentLog Fin.succ y b)
      (openPathIncidentLog Fin.castSucc y b) j) = openPathVertexRatio y b := by
  have hL : maskedShareNumerator (openPathSlots b) (openPathIncidentLog Fin.succ y b)
      (openPathIncidentLog Fin.castSucc y b) 0 = openPathVertexLeft y b := by
    by_cases hb : 0 < b.val
    · let e : Fin n := ⟨b.val-1,by have := b.isLt; omega⟩
      have he : e.succ=b := Fin.ext (by simp [e]; omega)
      have hS : (0 : Fin 3) ∈ openPathSlots b := by simp [openPathSlots,hb]
      rw [maskedShareNumerator,ite_eq_left hS,show shareNumerator _ _ (0 : Fin 3) =
        Real.exp (-openPathIncidentLog Fin.succ y b) by simp [shareNumerator],← he,openPathIncidentLog_succ]
      exact (sum_incident_of_injective Fin.succ (Fin.succ_injective n) (fun i ↦ Real.exp (-y i)) _ e rfl).symm
    · have hS : (0 : Fin 3) ∉ openPathSlots b := by simp [openPathSlots,hb]
      rw [maskedShareNumerator,ite_eq_right hS]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hi : i.succ≠b := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_succ] at this
        omega
      rw [ite_eq_right hi]
  have hR : maskedShareNumerator (openPathSlots b) (openPathIncidentLog Fin.succ y b)
      (openPathIncidentLog Fin.castSucc y b) 2 = openPathVertexRight y b := by
    by_cases hb : b.val < n
    · let e : Fin n := ⟨b.val,hb⟩
      have he : e.castSucc=b := Fin.ext rfl
      have hS : (2 : Fin 3) ∈ openPathSlots b := by simp [openPathSlots,hb]
      rw [maskedShareNumerator,ite_eq_left hS,show shareNumerator _ _ (2 : Fin 3) =
        Real.exp (openPathIncidentLog Fin.castSucc y b) by simp [shareNumerator],← he,openPathIncidentLog_castSucc]
      exact (sum_incident_of_injective Fin.castSucc (Fin.castSucc_injective n) (fun i ↦ Real.exp (y i)) _ e rfl).symm
    · have hS : (2 : Fin 3) ∉ openPathSlots b := by simp [openPathSlots,hb]
      rw [maskedShareNumerator,ite_eq_right hS]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hi : i.castSucc≠b := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc] at this
        exact hb (this ▸ i.isLt)
      rw [ite_eq_right hi]
  have hM : maskedShareNumerator (openPathSlots b) (openPathIncidentLog Fin.succ y b)
      (openPathIncidentLog Fin.castSucc y b) 1 = 1 := by simp [maskedShareNumerator,shareNumerator]
  rw [Fin.sum_univ_three,hL,hM,hR,openPathVertexRatio]
  ring

theorem sum_openPathMaskedShare (y : Fin n → ℝ) (b : Fin (n+1)) :
    (∑ i : Fin 3, openPathMaskedShare y b i)=1 := by
  unfold openPathMaskedShare maskedLocalShare
  rw [← Finset.sum_div,sum_maskedShareNumerator_openPath,div_self (openPathVertexRatio_pos y b).ne']

theorem openKernelNeighborMass_aligned_div_eq_pathRatio {W : ℕ} (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (b : Fin (n+1)) :
    openKernelNeighborMass (alignedVector a μ) b / μ b = openPathVertexRatio (pathLogMassIncrements μ) b := by
  have hm : blockMass (alignedVector a μ) = μ := funext fun j ↦ blockMass_alignedVector a μ j (hμ j).le
  simpa only [hm] using openKernelNeighborMass_div_eq_openPathVertexRatio (alignedVector a μ)
    (fun j ↦ by rw [hm]; exact hμ j) b

theorem openPathMaskedShare_center_eq {W : ℕ} (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (b : Fin (n+1)) :
    openPathMaskedShare (pathLogMassIncrements μ) b 1 = μ b / openKernelNeighborMass (alignedVector a μ) b := by
  unfold openPathMaskedShare maskedLocalShare
  rw [sum_maskedShareNumerator_openPath,← openKernelNeighborMass_aligned_div_eq_pathRatio a μ hμ b]
  simp [maskedShareNumerator,shareNumerator]

theorem openPathMaskedShare_outward_eq {W : ℕ} (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (b : Fin (n+1)) (e : Fin n) (he : PathIncident b e) :
    openPathMaskedShare (pathLogMassIncrements μ) b (pathBondOutwardSlot b e) =
      μ (pathBondOutwardVertex b e) / openKernelNeighborMass (alignedVector a μ) b := by
  let y := pathLogMassIncrements μ
  have hS := pathBondOutwardSlot_mem b e he
  have hn : shareNumerator (openPathIncidentLog Fin.succ y b)
      (openPathIncidentLog Fin.castSucc y b) (pathBondOutwardSlot b e) = μ (pathBondOutwardVertex b e) / μ b := by
    rcases he with he | he
    · subst b
      have hl := pathBond_castSucc_ne_succ e
      simp [shareNumerator,pathBondOutwardSlot,pathBondOutwardVertex,hl,openPathIncidentLog_castSucc,
        y,pathLogMassIncrements,Real.exp_sub,Real.exp_log (hμ e.succ),Real.exp_log (hμ e.castSucc)]
    · subst b
      simp [shareNumerator,pathBondOutwardSlot,pathBondOutwardVertex,openPathIncidentLog_succ,
        y,pathLogMassIncrements,neg_sub,Real.exp_sub,Real.exp_log (hμ e.succ),Real.exp_log (hμ e.castSucc)]
  unfold openPathMaskedShare maskedLocalShare
  rw [sum_maskedShareNumerator_openPath,← openKernelNeighborMass_aligned_div_eq_pathRatio a μ hμ b,
    maskedShareNumerator,ite_eq_left hS,hn,div_div_div_cancel_right₀ (hμ b).ne']

private theorem sqrt_product_mul_exp_log_half (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x*y) * Real.exp ((Real.log x - Real.log y)/2) = x := by
  have h : Real.exp ((Real.log x - Real.log y)/2) = Real.sqrt (x/y) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (div_pos hx hy),Real.log_div hx.ne' hy.ne']
    congr 1
    ring
  rw [h,← Real.sqrt_mul (mul_nonneg hx.le hy.le)]
  have hm : x*y*(x/y) = x^2 := by field_simp
  rw [hm,Real.sqrt_sq hx.le]

/-- One symmetric square-root mass is extracted from each assigned bond. -/
theorem pathBondOutward_mass_eq_rootRatio (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b)
    (b : Fin (n+1)) (e : Fin n) (he : PathIncident b e) :
    let y := pathLogMassIncrements μ
    μ (pathBondOutwardVertex b e) = Real.sqrt (μ e.castSucc * μ e.succ) *
      shareRootRatio (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b)
        (pathBondOutwardSlot b e) := by
  dsimp only
  rcases he with he | he
  · subst b
    simp only [pathBondOutwardVertex,pathBondOutwardSlot,ite_eq_right (pathBond_castSucc_ne_succ e),
      openPathIncidentLog_castSucc,shareRootRatio]
    norm_num
    rw [mul_comm (μ e.castSucc) (μ e.succ)]
    exact (sqrt_product_mul_exp_log_half (μ e.succ) (μ e.castSucc) (hμ _) (hμ _)).symm
  · subst b
    simp only [pathBondOutwardVertex,pathBondOutwardSlot,openPathIncidentLog_succ,
      shareRootRatio,pathLogMassIncrements,neg_sub]
    exact (sqrt_product_mul_exp_log_half (μ e.castSucc) (μ e.succ) (hμ _) (hμ _)).symm

end NHBandPoisson
