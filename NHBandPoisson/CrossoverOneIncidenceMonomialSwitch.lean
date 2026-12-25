module

public import NHBandPoisson.CrossoverCubicLeadingShearClassification
public import NHBandPoisson.CrossoverHigherTopMonomialSwitch

/-! The one-incidence monomial estimate holds at any ambient rank,
including when the higher pair lies in a leading frame. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "C[" k "]" => Fin 2 × GinibreHermitianComponent k

set_option maxHeartbeats 14500000 in
theorem tendsto_measure_crossoverOneIncidenceMonomialSwitch
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ᶠ i in atTop, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ (m : ℕ) (a : Fin 3 → C[k+1+m]) (p₀ p₁ p₂ : FlagLowerEntry (k + 1 + m)),
      crossoverFrameComplexComponentShear (a 0).2 = some p₀ →
      crossoverFrameComplexComponentShear (a 1).2 = some p₁ →
      crossoverFrameComplexComponentShear (a 2).2 = some p₂ →
      p₀.2.val.val = k → k < p₁.2.val.val → p₁.2.val.val = p₂.2.val.val → p₁ ≠ p₂ →
      Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1 + m) {p |
        ε ≤ ‖crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
          (Real.sqrt (W i)) k a p‖}) atTop (𝓝 0) := by
  intro m
  induction m with
  | zero =>
    intro a p₀ p₁ p₂ ha₀ ha₁ ha₂ h₀ h₁ h₂ hp
    have h := p₁.2.val.isLt
    omega
  | succ m ih =>
    intro a p₀ p₁ p₂ ha₀ ha₁ ha₂ h₀ h₁ h₂ hp
    let r := k + 1 + m
    by_cases hLast : p₁.2.val.val = r
    · obtain ⟨b, hb⟩ := exists_crossoverFrameDriverShearEntry_of_row (k := k) (m := m + 1) p₀ h₀
      obtain ⟨c, hc⟩ := exists_crossoverFrameDriverShearEntry_of_row (k := r) (m := 0) p₁ hLast
      obtain ⟨d, hd⟩ := exists_crossoverFrameDriverShearEntry_of_row (k := r) (m := 0) p₂ (h₂.symm.trans hLast)
      have hcd : c ≠ d := fun he ↦ hp (hc.symm.trans (he ▸ hd))
      let e (i : ℕ) := crossoverFrameAdjacentSitePerm (n i + 1) (a 0).1
      let f (i : ℕ) := crossoverFrameAdjacentSitePerm (n i + 1) (a 1).1
      let g (i : ℕ) := crossoverFrameAdjacentSitePerm (n i + 1) (a 2).1
      have h := tendsto_measure_crossoverHigherTopMonomialSwitch hδ hδ' hk m n q W hq hBulk
        hW hWide hn hWidth (fun i j ↦ e i j) f g b c d hcd (a 0).2 (a 1).2 (a 2).2
        (ha₀.trans (congrArg some hb.symm)) (ha₁.trans (congrArg some hc.symm))
        (ha₂.trans (congrArg some hd.symm)) hε
      simpa only [e, f, g, Nat.add_succ, crossoverDriverCubicMonomialSwitch,
        crossoverDriverCubicMonomialSum, Fin.prod_univ_three] using h
    · have hLt₀ : p₀.2.val.val < r := by dsimp [r]; omega
      have hLt₁ : p₁.2.val.val < r := by
        have hBound := p₁.2.val.isLt
        change p₁.2.val.val < r + 1 at hBound
        omega
      have hLt₂ : p₂.2.val.val < r := h₂ ▸ hLt₁
      obtain ⟨b₀, q₀, hb₀, hq₀, hB₀⟩ :=
        exists_crossoverFrameLeadingComplexComponent_of_shear (r := r) (a 0).2 p₀ ha₀ hLt₀
      obtain ⟨b₁, q₁, hb₁, hq₁, hB₁⟩ :=
        exists_crossoverFrameLeadingComplexComponent_of_shear (r := r) (a 1).2 p₁ ha₁ hLt₁
      obtain ⟨b₂, q₂, hb₂, hq₂, hB₂⟩ :=
        exists_crossoverFrameLeadingComplexComponent_of_shear (r := r) (a 2).2 p₂ ha₂ hLt₂
      have e₀ : q₀.2.val.val = p₀.2.val.val :=
        congrArg (fun t : FlagLowerEntry (r + 1) ↦ t.2.val.val) hq₀
      have e₁ : q₁.2.val.val = p₁.2.val.val :=
        congrArg (fun t : FlagLowerEntry (r + 1) ↦ t.2.val.val) hq₁
      have e₂ : q₂.2.val.val = p₂.2.val.val :=
        congrArg (fun t : FlagLowerEntry (r + 1) ↦ t.2.val.val) hq₂
      have hNe : q₁ ≠ q₂ := fun he ↦ hp (hq₁.symm.trans (he ▸ hq₂))
      let a' : Fin 3 → C[r] := ![((a 0).1, b₀), ((a 1).1, b₁), ((a 2).1, b₂)]
      have ha' : crossoverLiftCubicMonomial a' 1 = a := by
        funext j
        fin_cases j
        · exact Prod.ext rfl hb₀
        · exact Prod.ext rfl hb₁
        · exact Prod.ext rfl hb₂
      have h := ih a' q₀ q₁ q₂ hB₀ hB₁ hB₂ (e₀.trans h₀) (e₁.symm ▸ h₁) (e₁.trans (h₂.trans e₂.symm)) hNe
      have hLift := tendsto_measure_crossoverDriverCubicMonomialSwitch_lift r 1 k n q W
        (fun i ↦ Real.sqrt (W i)) a' h
      rw [ha'] at hLift
      exact hLift

end NHBandPoisson
