module

public import NHBandPoisson.GinibreFrameTangentRowSplit

/-! Split the real orthonormal coordinates into the leading frame,
the new diagonal and the real and imaginary parts of the new row. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverShearComponentEquiv (k : ℕ) : (Fin k ⊕ Fin k) ≃ (Fin k × Fin 2) where
  toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  invFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv := by
    rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, d⟩
    fin_cases d <;> simp

def crossoverFrameComponentSplit (k : ℕ) : GinibreHermitianComponent (k + 1) ≃
    GinibreHermitianComponent k ⊕ (Fin 1 ⊕ (Fin k × Fin 2)) :=
  let P := FlagLowerEntry k ⊕ FlagLowerEntry k
  let e : Fin (k + 1) ≃ Fin k ⊕ Fin 1 := finSumFinEquiv.symm
  let e₀ := ((e.sumCongr (Equiv.refl P)).trans (Equiv.sumAssoc (Fin k) (Fin 1) P)).trans
    (((Equiv.refl (Fin k)).sumCongr (Equiv.sumComm (Fin 1) P)).trans
      (Equiv.sumAssoc (Fin k) P (Fin 1)).symm)
  ((ginibreTangentRowIndexSplit k).trans (e₀.sumCongr (crossoverShearComponentEquiv k))).trans
    (Equiv.sumAssoc (GinibreHermitianComponent k) (Fin 1) (Fin k × Fin 2))

@[simp] theorem crossoverFrameComponentSplit_diag {k : ℕ} (i : Fin k) :
    crossoverFrameComponentSplit k (.inl i.castSucc) = .inl (.inl i) := by
  simp [crossoverFrameComponentSplit, ginibreTangentRowIndexSplit_diag, finSumFinEquiv_symm_apply_castSucc]

@[simp] theorem crossoverFrameComponentSplit_last_diag (k : ℕ) :
    crossoverFrameComponentSplit k (.inl (Fin.last k)) = .inr (.inl 0) := by
  simp [crossoverFrameComponentSplit, ginibreTangentRowIndexSplit_diag, finSumFinEquiv_symm_last]

@[simp] theorem crossoverFrameComponentSplit_leading_re {k : ℕ} (p : FlagLowerEntry k) :
    crossoverFrameComponentSplit k (.inr (.inl (hermitianLeadingUpperEntry p))) =
      .inl (.inr (.inl p)) := by
  simp [crossoverFrameComponentSplit, ginibreTangentRowIndexSplit_leading_re]

@[simp] theorem crossoverFrameComponentSplit_leading_im {k : ℕ} (p : FlagLowerEntry k) :
    crossoverFrameComponentSplit k (.inr (.inr (hermitianLeadingUpperEntry p))) =
      .inl (.inr (.inr p)) := by
  simp [crossoverFrameComponentSplit, ginibreTangentRowIndexSplit_leading_im]

@[simp] theorem crossoverFrameComponentSplit_last_re {k : ℕ} (p : Fin k) :
    crossoverFrameComponentSplit k (.inr (.inl (hermitianLastUpperEntry p))) =
      .inr (.inr (p, 0)) := by
  simp [crossoverFrameComponentSplit, ginibreTangentRowIndexSplit_last_re, crossoverShearComponentEquiv]

@[simp] theorem crossoverFrameComponentSplit_last_im {k : ℕ} (p : Fin k) :
    crossoverFrameComponentSplit k (.inr (.inr (hermitianLastUpperEntry p))) =
      .inr (.inr (p, 1)) := by
  simp [crossoverFrameComponentSplit, ginibreTangentRowIndexSplit_last_im, crossoverShearComponentEquiv]

end NHBandPoisson
