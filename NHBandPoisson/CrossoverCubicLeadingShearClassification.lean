module

public import NHBandPoisson.CrossoverDriverCubicMonomial

/-! A shear below the last row is a leading coordinate of the
smaller rank, with its orientation preserved. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem exists_crossoverFrameLeadingComplexComponent_of_shear
    {r : ℕ} (a : GinibreHermitianComponent (r + 1)) (p : FlagLowerEntry (r + 1))
    (h : crossoverFrameComplexComponentShear a = some p) (hp : p.2.val.val < r) :
    ∃ b : GinibreHermitianComponent r, ∃ q : FlagLowerEntry r,
      crossoverFrameLeadingComplexComponent b = a ∧ hermitianLeadingUpperEntry q = p ∧
        crossoverFrameComplexComponentShear b = some q := by
  let e := hermitianLastUpperEntrySplit r
  have he : e (e.symm p) = p := Equiv.apply_symm_apply e p
  cases hs : e.symm p with
  | inl j =>
    rw [hs] at he
    have htop : hermitianLastUpperEntry j = p := he
    have hd := congrArg (fun a : FlagLowerEntry (r + 1) ↦ a.2.val.val) htop
    change r = p.2.val.val at hd
    omega
  | inr q =>
    rw [hs] at he
    have hq : hermitianLeadingUpperEntry q = p := he
    rcases a with i | (j | j)
    · simp [crossoverFrameComplexComponentShear] at h
    · have hj : j = p := Option.some.inj h
      exact ⟨.inr (.inl q), q, congrArg (fun t ↦ Sum.inr (Sum.inl t)) (hq.trans hj.symm), hq, rfl⟩
    · have hj : j = p := Option.some.inj h
      exact ⟨.inr (.inr q), q, congrArg (fun t ↦ Sum.inr (Sum.inr t)) (hq.trans hj.symm), hq, rfl⟩

theorem crossoverDriverCubicMonomialSwitch_eq_zero_of_outside
    {n r : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (j : Fin r) (a : Fin 3 → Fin 2 × GinibreHermitianComponent r)
    (ha : ∀ d, crossoverFrameComplexComponentShearRow (a d).2 ≠ some j)
    (p : CrossoverHierarchicalFrameDrivers n r) :
    crossoverDriverCubicMonomialSwitch K s j.val a p = 0 := by
  have h (d : Fin 3) (i : Fin (n + 1)) :
      crossoverStandardizedDriverHybridComponent K s (j.val + 1) p i (a d).2 =
        crossoverStandardizedDriverHybridComponent K s j.val p i (a d).2 := by
    unfold crossoverStandardizedDriverHybridComponent crossoverFrameDriverShearHybrid
    rw [crossoverFrameComplexComponent_shearHybrid_succ, ite_eq_right (ha d)]
  unfold crossoverDriverCubicMonomialSwitch crossoverDriverCubicMonomialSum
  simp only [h, sub_self, zero_div]

end NHBandPoisson
