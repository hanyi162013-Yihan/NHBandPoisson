module

public import NHBandPoisson.CrossoverFrameCubicShearRows

/-! Express the directed classification in the coordinates used by
the hierarchical sampler, including the distinct columns of a higher row. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverFrameComplexComponentShear {k : ℕ} :
    GinibreHermitianComponent k → Option (FlagLowerEntry k)
  | .inl _ => none
  | .inr (.inl p) | .inr (.inr p) => some p

def crossoverFrameComplexComponentShearRow {k : ℕ} (a : GinibreHermitianComponent k) : Option (Fin k) :=
  (crossoverFrameComplexComponentShear a).map (fun p ↦ p.2.val)

private theorem edge_eq_of_componentShear {k : ℕ} {a : GinibreHermitianComponent k} {p : FlagLowerEntry k}
    (h : crossoverFrameComplexComponentShear a = some p) :
    crossoverFrameComplexComponentEdge a = (p.1, p.2.val) ∨
      crossoverFrameComplexComponentEdge a = (p.2.val, p.1) := by
  rcases a with i | (q | q)
  · simp [crossoverFrameComplexComponentShear] at h
  · have hq : q = p := Option.some.inj h
    exact Or.inl (hq ▸ rfl)
  · have hq : q = p := Option.some.inj h
    exact Or.inr (hq ▸ rfl)

private theorem edge_diag_iff_componentShear_none {k : ℕ} (a : GinibreHermitianComponent k) :
    (crossoverFrameComplexComponentEdge a).1 = (crossoverFrameComplexComponentEdge a).2 ↔
      crossoverFrameComplexComponentShear a = none := by
  rcases a with i | (p | p)
  · simp [crossoverFrameComplexComponentEdge, crossoverFrameComplexComponentShear]
  · simp [crossoverFrameComplexComponentEdge, crossoverFrameComplexComponentShear, p.2.property.ne]
  · simp [crossoverFrameComplexComponentEdge, crossoverFrameComplexComponentShear, p.2.property.ne.symm]

private theorem edge_info_of_componentShear {k : ℕ} {a : GinibreHermitianComponent k} {p : FlagLowerEntry k}
    (h : crossoverFrameComplexComponentShear a = some p) :
    (crossoverFrameComplexComponentEdge a).1 ≠ (crossoverFrameComplexComponentEdge a).2 ∧
      crossoverShearRow (crossoverFrameComplexComponentEdge a) = p.2.val := by
  rcases edge_eq_of_componentShear h with he | he <;> rw [he]
  · exact ⟨p.2.property.ne, max_eq_right p.2.property.le⟩
  · exact ⟨p.2.property.ne.symm, max_eq_left p.2.property.le⟩

private theorem componentShear_of_row {k : ℕ} {a : GinibreHermitianComponent k} {i : Fin k}
    (h : crossoverFrameComplexComponentShearRow a = some i) :
    ∃ p : FlagLowerEntry k, crossoverFrameComplexComponentShear a = some p ∧ p.2.val = i := by
  unfold crossoverFrameComplexComponentShearRow at h
  cases hp : crossoverFrameComplexComponentShear a with
  | none => rw [hp] at h; simp at h
  | some p =>
    rw [hp] at h
    exact ⟨p, rfl, Option.some.inj h⟩

local notation "C[" k "]" => Fin 2 × GinibreHermitianComponent (k + 1)

theorem crossoverFrameCubicBalanced_comp_perm {k : ℕ} (r : Fin 3 → C[k]) (e : Equiv.Perm (Fin 3)) :
    crossoverFrameCubicBalanced (r ∘ e) ↔ crossoverFrameCubicBalanced r := by
  unfold crossoverFrameCubicBalanced
  refine forall_congr' fun i ↦ ?_
  change (∑ d, crossoverFrameComplexPositiveCharge (r (e d)).2 i) =
      (∑ d, crossoverFrameComplexNegativeCharge (r (e d)).2 i) ↔ _
  rw [Equiv.sum_comp e (fun d ↦ crossoverFrameComplexPositiveCharge (r d).2 i),
    Equiv.sum_comp e (fun d ↦ crossoverFrameComplexNegativeCharge (r d).2 i)]

theorem crossoverFrameCubicBalanced_third_outside_shearRow {k : ℕ}
    (r : Fin 3 → C[k]) (h : crossoverFrameCubicBalanced r) (i : Fin (k + 1))
    (h₀ : crossoverFrameComplexComponentShearRow (r 0).2 = some i)
    (h₁ : crossoverFrameComplexComponentShearRow (r 1).2 = some i) :
    crossoverFrameComplexComponentShearRow (r 2).2 ≠ some i := by
  intro h₂
  obtain ⟨p₀, hp₀, he₀⟩ := componentShear_of_row h₀
  obtain ⟨p₁, hp₁, he₁⟩ := componentShear_of_row h₁
  obtain ⟨p₂, hp₂, he₂⟩ := componentShear_of_row h₂
  obtain ⟨ha, hra⟩ := edge_info_of_componentShear hp₀
  obtain ⟨hb, hrb⟩ := edge_info_of_componentShear hp₁
  obtain ⟨hc, hrc⟩ := edge_info_of_componentShear hp₂
  exact crossoverCubic_not_three_same_shearRow _ _ _ ha hb hc
    ((crossoverFrameCubicBalanced_iff_charge_zero r).mp h)
    ((hrb.trans he₁).trans (hra.trans he₀).symm)
    ((hrc.trans he₂).trans (hra.trans he₀).symm)

theorem crossoverFrameCubicBalanced_unique_shearRow {k : ℕ}
    (r : Fin 3 → C[k]) (h : crossoverFrameCubicBalanced r) (i : Fin (k + 1))
    (h₀ : crossoverFrameComplexComponentShearRow (r 0).2 = some i)
    (h₁ : crossoverFrameComplexComponentShearRow (r 1).2 ≠ some i)
    (h₂ : crossoverFrameComplexComponentShearRow (r 2).2 ≠ some i) :
    ∃ p q : FlagLowerEntry (k + 1),
      crossoverFrameComplexComponentShear (r 1).2 = some p ∧
      crossoverFrameComplexComponentShear (r 2).2 = some q ∧
      i < p.2.val ∧ p.2.val = q.2.val ∧ p ≠ q := by
  let a := crossoverFrameComplexComponentEdge (r 0).2
  let b := crossoverFrameComplexComponentEdge (r 1).2
  let c := crossoverFrameComplexComponentEdge (r 2).2
  obtain ⟨s, hs, hsi⟩ := componentShear_of_row h₀
  obtain ⟨ha, hAs⟩ := edge_info_of_componentShear hs
  have hAi : crossoverShearRow a = i := hAs.trans hsi
  have hOther (d : GinibreHermitianComponent (k + 1))
      (hd : crossoverFrameComplexComponentShearRow d ≠ some i) :
      (crossoverFrameComplexComponentEdge d).1 = (crossoverFrameComplexComponentEdge d).2 ∨
        crossoverShearRow (crossoverFrameComplexComponentEdge d) ≠ crossoverShearRow a := by
    cases he : crossoverFrameComplexComponentShear d with
    | none => exact Or.inl ((edge_diag_iff_componentShear_none d).2 he)
    | some v =>
      right
      rw [(edge_info_of_componentShear he).2, hAi]
      intro hv
      apply hd
      simp only [crossoverFrameComplexComponentShearRow, he, Option.map_some, hv]
  obtain ⟨hb, hc, hHi, hRow, hDiff, hRev⟩ := crossoverCubic_unique_shearRow_higher_pair a b c ha
    ((crossoverFrameCubicBalanced_iff_charge_zero r).mp h) (hOther (r 1).2 h₁) (hOther (r 2).2 h₂)
  cases hp : crossoverFrameComplexComponentShear (r 1).2 with
  | none => exact (hb ((edge_diag_iff_componentShear_none _).2 hp)).elim
  | some p =>
    cases hq : crossoverFrameComplexComponentShear (r 2).2 with
    | none => exact (hc ((edge_diag_iff_componentShear_none _).2 hq)).elim
    | some q =>
      have hB : crossoverShearRow b = p.2.val := (edge_info_of_componentShear hp).2
      have hC : crossoverShearRow c = q.2.val := (edge_info_of_componentShear hq).2
      refine ⟨p, q, rfl, rfl, hAi ▸ hB ▸ hHi, hB ▸ hC ▸ hRow, ?_⟩
      intro he
      subst q
      rcases edge_eq_of_componentShear hp with hBp | hBp <;>
        rcases edge_eq_of_componentShear hq with hCp | hCp
      · exact hDiff (hBp.trans hCp.symm)
      · apply hRev
        rw [show b = _ from hBp, show c = _ from hCp]
      · apply hRev
        rw [show b = _ from hBp, show c = _ from hCp]
      · exact hDiff (hBp.trans hCp.symm)

end NHBandPoisson
