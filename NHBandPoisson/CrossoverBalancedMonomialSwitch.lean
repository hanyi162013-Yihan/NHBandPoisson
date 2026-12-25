module

public import NHBandPoisson.CrossoverOneIncidenceMonomialSwitch
public import NHBandPoisson.CrossoverTwoIncidenceMonomialSwitch

/-! The phase classification guarantees that every balanced cubic
monomial is covered by a vanishing row-switch estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "C[" k "]" => Fin 2 × GinibreHermitianComponent k

private theorem cubic_third_outside_of_balance {r : ℕ} (v : Fin 3 → C[r])
    (h : ∀ i : Fin r, (∑ d, crossoverFrameComplexPositiveCharge (v d).2 i) =
      ∑ d, crossoverFrameComplexNegativeCharge (v d).2 i) (row : Fin r)
    (h₀ : crossoverFrameComplexComponentShearRow (v 0).2 = some row)
    (h₁ : crossoverFrameComplexComponentShearRow (v 1).2 = some row) :
    crossoverFrameComplexComponentShearRow (v 2).2 ≠ some row := by
  cases r with
  | zero => exact Fin.elim0 row
  | succ r => exact crossoverFrameCubicBalanced_third_outside_shearRow v h row h₀ h₁

private theorem cubic_higher_columns_of_balance {r : ℕ} (v : Fin 3 → C[r])
    (h : ∀ i : Fin r, (∑ d, crossoverFrameComplexPositiveCharge (v d).2 i) =
      ∑ d, crossoverFrameComplexNegativeCharge (v d).2 i) (row : Fin r)
    (h₀ : crossoverFrameComplexComponentShearRow (v 0).2 = some row)
    (h₁ : crossoverFrameComplexComponentShearRow (v 1).2 ≠ some row)
    (h₂ : crossoverFrameComplexComponentShearRow (v 2).2 ≠ some row) :
    ∃ p q : FlagLowerEntry r, crossoverFrameComplexComponentShear (v 1).2 = some p ∧
      crossoverFrameComplexComponentShear (v 2).2 = some q ∧
        row < p.2.val ∧ p.2.val = q.2.val ∧ p ≠ q := by
  cases r with
  | zero => exact Fin.elim0 row
  | succ r => exact crossoverFrameCubicBalanced_unique_shearRow v h row h₀ h₁ h₂

set_option maxHeartbeats 17000000 in
theorem tendsto_measure_crossoverBalancedMonomialSwitch
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (a : Fin 3 → C[k+1+m]) (ha : ∀ i : Fin (k + 1 + m),
      (∑ d, crossoverFrameComplexPositiveCharge (a d).2 i) =
        ∑ d, crossoverFrameComplexNegativeCharge (a d).2 i)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1 + m) {p |
      ε ≤ ‖crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
        (Real.sqrt (W i)) k a p‖}) atTop (𝓝 0) := by
  let r := k + 1 + m
  let row : Fin r := ⟨k, by dsimp [r]; omega⟩
  let H (v : Fin 3 → C[r]) : Prop :=
    ∀ i : Fin r, (∑ d, crossoverFrameComplexPositiveCharge (v d).2 i) =
      ∑ d, crossoverFrameComplexNegativeCharge (v d).2 i
  have ha' : H a := ha
  let Q (v : Fin 3 → C[r]) : Prop :=
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) r {p |
      ε ≤ ‖crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
        (Real.sqrt (W i)) k v p‖}) atTop (𝓝 0)
  let InRow (v : Fin 3 → C[r]) (d : Fin 3) :=
    crossoverFrameComplexComponentShearRow (v d).2 = some row
  have hHP (v : Fin 3 → C[r]) (σ : Equiv.Perm (Fin 3)) : H (v ∘ σ) ↔ H v := by
    unfold H
    refine forall_congr' fun i ↦ ?_
    change (∑ d, crossoverFrameComplexPositiveCharge (v (σ d)).2 i) =
        (∑ d, crossoverFrameComplexNegativeCharge (v (σ d)).2 i) ↔ _
    rw [Equiv.sum_comp σ (fun d ↦ crossoverFrameComplexPositiveCharge (v d).2 i),
      Equiv.sum_comp σ (fun d ↦ crossoverFrameComplexNegativeCharge (v d).2 i)]
  have hQP (v : Fin 3 → C[r]) (σ : Equiv.Perm (Fin 3)) : Q (v ∘ σ) ↔ Q v := by
    unfold Q
    simp_rw [crossoverDriverCubicMonomialSwitch_perm]
  have hExtract (v : Fin 3 → C[r]) (d : Fin 3) (h : InRow v d) :
      ∃ b : Fin k, crossoverFrameComplexComponentShear (v d).2 =
        some (crossoverFrameDriverShearEntry k b m) := by
    obtain ⟨p, hp, hr⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b, hb⟩ := exists_crossoverFrameDriverShearEntry_of_row (k := k) (m := m) p
      (congrArg Fin.val hr)
    exact ⟨b, hp.trans (congrArg some hb.symm)⟩
  have hTwo (v : Fin 3 → C[r]) (hv : H v) (h₀ : InRow v 0) (h₁ : InRow v 1) : Q v := by
    have h₂ : ¬ InRow v 2 := cubic_third_outside_of_balance v hv row h₀ h₁
    obtain ⟨b, hb⟩ := hExtract v 0 h₀
    obtain ⟨c, hc⟩ := hExtract v 1 h₁
    let e (i : ℕ) := crossoverFrameAdjacentSitePerm (n i + 1) (v 0).1
    let f (i : ℕ) := crossoverFrameAdjacentSitePerm (n i + 1) (v 1).1
    let g (i : ℕ) := crossoverFrameAdjacentSitePerm (n i + 1) (v 2).1
    have h := tendsto_measure_crossoverTwoIncidenceMonomialSwitch hδ hδ' hk m n q W hq hBulk
      hW hWide hn hWidth e f (fun i j ↦ g i j) b c (v 0).2 (v 1).2 (v 2).2 hb hc h₂ hε
    simpa only [Q, r, e, f, g, crossoverDriverCubicMonomialSwitch,
      crossoverDriverCubicMonomialSum, Fin.prod_univ_three] using h
  have hOne (v : Fin 3 → C[r]) (hv : H v) (h₀ : InRow v 0) (h₁ : ¬ InRow v 1) (h₂ : ¬ InRow v 2) : Q v := by
    obtain ⟨p₀, hp₀, hr₀⟩ := Option.map_eq_some_iff.mp h₀
    have hColumns := cubic_higher_columns_of_balance v hv row h₀ h₁ h₂
    obtain ⟨p₁, p₂, hp₁, hp₂, hh, he, hne⟩ := hColumns
    exact tendsto_measure_crossoverOneIncidenceMonomialSwitch hδ hδ' hk n q W hq hBulk hW hWide
      (Eventually.of_forall hn) hWidth hε m v p₀ p₁ p₂ hp₀ hp₁ hp₂ (congrArg Fin.val hr₀)
      hh (congrArg Fin.val he) hne
  change Q a
  by_cases hAny : ∃ d, InRow a d
  · obtain ⟨d, hd⟩ := hAny
    let σ := Equiv.swap (0 : Fin 3) d
    let v := a ∘ σ
    have hv : H v := (hHP a σ).2 ha'
    have h₀ : InRow v 0 := by
      change crossoverFrameComplexComponentShearRow (a (Equiv.swap 0 d 0)).2 = some row
      rw [Equiv.swap_apply_left]
      exact hd
    apply (hQP a σ).1
    by_cases h₁ : InRow v 1
    · exact hTwo v hv h₀ h₁
    · by_cases h₂ : InRow v 2
      · let τ := Equiv.swap (1 : Fin 3) 2
        apply (hQP v τ).1
        apply hTwo _ ((hHP v τ).2 hv)
        · change crossoverFrameComplexComponentShearRow (v (Equiv.swap 1 2 0)).2 = some row
          rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
          exact h₀
        · change crossoverFrameComplexComponentShearRow (v (Equiv.swap 1 2 1)).2 = some row
          rw [Equiv.swap_apply_left]
          exact h₂
      · exact hOne v hv h₀ h₁ h₂
  · have hNone (j : Fin 3) : ¬ InRow a j := fun hd ↦ hAny ⟨j, hd⟩
    have hZero (i : ℕ) (p : CrossoverHierarchicalFrameDrivers (n i) r) :
        crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
          (Real.sqrt (W i)) k a p = 0 :=
      crossoverDriverCubicMonomialSwitch_eq_zero_of_outside _ _ row a hNone p
    unfold Q
    simp_rw [hZero, norm_zero, not_le.mpr hε, Set.ofPred_false, measure_empty]
    exact tendsto_const_nhds

end NHBandPoisson
