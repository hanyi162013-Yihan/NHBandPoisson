module

public import NHBandPoisson.GinibreFrameTangentGaussian
public import NHBandPoisson.GinibreFrameRankArray

/-! Under the tangent bridge law the last row's real and imaginary
components are independent of the diagonals and all leading shears. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

abbrev GinibreTangentFrozenComponent (k : ℕ) :=
  Fin (k+1) ⊕ (FlagLowerEntry k ⊕ FlagLowerEntry k)

abbrev GinibreTangentShearComponent (k : ℕ) := Fin k ⊕ Fin k

def ginibreTangentRowIndexSplit (k : ℕ) :
    GinibreHermitianComponent (k+1) ≃
      GinibreTangentFrozenComponent k ⊕ GinibreTangentShearComponent k :=
  let D := Fin (k+1)
  let B := Fin k
  let P := FlagLowerEntry k
  let e := (hermitianLastUpperEntrySplit k).symm
  ((Equiv.refl D).sumCongr
    (((e.sumCongr e).trans (Equiv.sumSumSumComm B P B P)).trans
      (Equiv.sumComm (B ⊕ B) (P ⊕ P)))).trans
        (Equiv.sumAssoc D (P ⊕ P) (B ⊕ B)).symm

theorem ginibreTangentRowIndexSplit_diag {k : ℕ} (i : Fin (k+1)) :
    ginibreTangentRowIndexSplit k (.inl i) = .inl (.inl i) := rfl

theorem ginibreTangentRowIndexSplit_leading_re {k : ℕ} (p : FlagLowerEntry k) :
    ginibreTangentRowIndexSplit k (.inr (.inl (hermitianLeadingUpperEntry p))) =
      .inl (.inr (.inl p)) := by
  have h : hermitianLeadingUpperEntry p = hermitianLastUpperEntrySplit k (.inr p) := rfl
  rw [h]
  unfold ginibreTangentRowIndexSplit
  simp

theorem ginibreTangentRowIndexSplit_leading_im {k : ℕ} (p : FlagLowerEntry k) :
    ginibreTangentRowIndexSplit k (.inr (.inr (hermitianLeadingUpperEntry p))) =
      .inl (.inr (.inr p)) := by
  have h : hermitianLeadingUpperEntry p = hermitianLastUpperEntrySplit k (.inr p) := rfl
  rw [h]
  unfold ginibreTangentRowIndexSplit
  simp

theorem ginibreTangentRowIndexSplit_last_re {k : ℕ} (j : Fin k) :
    ginibreTangentRowIndexSplit k (.inr (.inl (hermitianLastUpperEntry j))) =
      .inr (.inl j) := by
  have h : hermitianLastUpperEntry j = hermitianLastUpperEntrySplit k (.inl j) := rfl
  rw [h]
  unfold ginibreTangentRowIndexSplit
  simp

theorem ginibreTangentRowIndexSplit_last_im {k : ℕ} (j : Fin k) :
    ginibreTangentRowIndexSplit k (.inr (.inr (hermitianLastUpperEntry j))) =
      .inr (.inr j) := by
  have h : hermitianLastUpperEntry j = hermitianLastUpperEntrySplit k (.inl j) := rfl
  rw [h]
  unfold ginibreTangentRowIndexSplit
  simp

def ginibreTangentRowSplit (k n : ℕ) :
    (GinibreHermitianComponent (k+1) → RingIncrements (n+1)) ≃ᵐ
      (GinibreTangentFrozenComponent k → RingIncrements (n+1)) ×
      (GinibreTangentShearComponent k → RingIncrements (n+1)) :=
  let t := fun _ : GinibreTangentFrozenComponent k ⊕ GinibreTangentShearComponent k ↦ RingIncrements (n+1)
  (MeasurableEquiv.piCongrLeft t (ginibreTangentRowIndexSplit k)).trans (MeasurableEquiv.sumPiEquivProdPi t)

theorem measurePreserving_ginibreTangentRowSplit (k n : ℕ) (q W : ℝ) :
    let ρ : Measure (RingIncrements (n+1)) := quadraticRingGaussianIncrementLaw q W n
    MeasurePreserving (ginibreTangentRowSplit k n) (ginibrePositiveFrameTangentGaussian (k+1) n q W)
      ((Measure.pi (fun _ : GinibreTangentFrozenComponent k ↦ ρ)).prod
        (Measure.pi (fun _ : GinibreTangentShearComponent k ↦ ρ))) := by
  intro ρ
  let e := ginibreTangentRowIndexSplit k
  let f := fun _ : GinibreTangentFrozenComponent k ⊕ GinibreTangentShearComponent k ↦ ρ
  exact (measurePreserving_sumPiEquivProdPi f).comp (measurePreserving_piCongrLeft f e)

theorem ginibreTangentRowSplit_read {k n : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1))
    (c : GinibreHermitianComponent (k+1)) :
    Sum.elim (ginibreTangentRowSplit k n x).1 (ginibreTangentRowSplit k n x).2
        (ginibreTangentRowIndexSplit k c) = x c := by
  let e := ginibreTangentRowIndexSplit k
  let t := fun _ : GinibreTangentFrozenComponent k ⊕ GinibreTangentShearComponent k ↦
    RingIncrements (n+1)
  let y := MeasurableEquiv.piCongrLeft t e x
  change Sum.elim (MeasurableEquiv.sumPiEquivProdPi t y).1
    (MeasurableEquiv.sumPiEquivProdPi t y).2 (e c) = x c
  have he (j : GinibreTangentFrozenComponent k ⊕ GinibreTangentShearComponent k) :
      Sum.elim (MeasurableEquiv.sumPiEquivProdPi t y).1
        (MeasurableEquiv.sumPiEquivProdPi t y).2 j = y j := by cases j <;> rfl
  rw [he]
  exact MeasurableEquiv.piCongrLeft_apply_apply e (β := t) x c

end NHBandPoisson
