module

public import NHBandPoisson.CrossoverSourceConjugatedAverages
public import NHBandPoisson.CrossoverBridgeConvergenceInProbability

/-! Centered subarc averages pass to random frame conjugations by
freezing on deterministic mesh cells. The freezing and averaging
events can be dependent. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 2400000 in
theorem tendsto_measureReal_crossoverSource_conjugated_sum_norm_gt
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (L : ℕ → ℕ) (H X : ∀ j, Ω j → Fin (L j) → M)
    (hTight : ∀ p > (0 : ℝ), ∃ C ≥ 0, ∀ᶠ j in atTop,
      (μ j).real {x | C < ∑ i, ‖X j x i‖} ≤ p)
    (hFreeze : ∀ p > (0 : ℝ), ∃ B ≥ 0, ∀ η > (0 : ℝ), ∃ m : ℕ,
      ∃ (cell : ∀ j, Fin (L j) → Fin m) (G : ∀ j, Ω j → Fin m → M) (Bad : ∀ j, Set (Ω j)),
      ∀ᶠ j in atTop, (μ j).real (Bad j) ≤ p ∧
        ∀ x ∉ Bad j,
          (∀ i, IsUnit (H j x i) ∧ ‖H j x i‖ ≤ B ∧ ‖(H j x i)⁻¹‖ ≤ B) ∧
          (∀ t, IsUnit (G j x t) ∧ ‖G j x t‖ ≤ B ∧ ‖(G j x t)⁻¹‖ ≤ B) ∧
          ∀ i, ‖H j x i - G j x (cell j i)‖ ≤ η)
    (hAverage : ∀ (S : ∀ j, Finset (Fin (L j))) (ε : ℝ), 0 < ε →
      Tendsto (fun j ↦ (μ j).real {x | ε < ‖∑ i ∈ S j, X j x i‖}) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun j ↦ (μ j).real
      {x | ε < ‖∑ i, H j x i * X j x i * (H j x i)⁻¹‖}) atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · intro p hp
    exact Eventually.of_forall fun _ ↦ hp.trans_le measureReal_nonneg
  · intro p hp
    obtain ⟨C, hC, hTail⟩ := hTight (p / 4) (by positivity)
    obtain ⟨B, hB, hMesh⟩ := hFreeze (p / 4) (by positivity)
    let η := (ε / 4) / ((B + B^3) * C + 1)
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨m, cell, G, Bad, hG⟩ := hMesh η hη
    let σ := (ε / 4) / (B^2 * (m : ℝ) + 1)
    have hσ : 0 < σ := by unfold σ; positivity
    let S (j : ℕ) (t : Fin m) := Finset.univ.filter (fun i ↦ cell j i = t)
    let E (j : ℕ) (t : Fin m) : Set (Ω j) := {x | σ < ‖∑ i ∈ S j t, X j x i‖}
    have hE : Tendsto (fun j ↦ ∑ t, (μ j).real (E j t)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun t _ ↦ hAverage (fun j ↦ S j t) σ hσ)
    filter_upwards [hTail, hG, hE.eventually_le_const (show 0 < p / 4 by positivity)] with j hj hG' hE'
    let R : Set (Ω j) := {x | C < ∑ i, ‖X j x i‖}
    have hSub : {x | ε < ‖∑ i, H j x i * X j x i * (H j x i)⁻¹‖} ⊆
        (R ∪ Bad j) ∪ ⋃ t, E j t := by
      intro x hx
      by_contra h
      have hN₁ : x ∉ R := fun hm ↦ h (Or.inl (Or.inl hm))
      have hN₂ : x ∉ Bad j := fun hm ↦ h (Or.inl (Or.inr hm))
      have hN₃ (t : Fin m) : x ∉ E j t := fun hm ↦ h (Or.inr (mem_iUnion_of_mem t hm))
      obtain ⟨hH, hU, hClose⟩ := hG'.2 x hN₂
      have hRaw : (∑ i, ‖X j x i‖) ≤ C := le_of_not_gt hN₁
      have hArc (t : Fin m) : ‖∑ i ∈ S j t, X j x i‖ ≤ σ := le_of_not_gt (hN₃ t)
      have hBnd := norm_crossoverSource_sum_conjugated_sub_scalar_le (cell j)
        (H j x) (X j x) (G j x) (fun _ ↦ 0) hB hη.le hH hU hClose
      simp only [Finset.sum_const_zero, zero_smul, sub_zero] at hBnd
      have hS : (∑ t, ‖∑ i ∈ S j t, X j x i‖) ≤ (m : ℝ) * σ := by
        exact (Finset.sum_le_sum fun t _ ↦ hArc t).trans_eq (by simp [nsmul_eq_mul])
      have hLin : (B + B^3) * η * C ≤ ε / 4 := by
        have hEq : ((B + B^3) * C + 1) * η = ε / 4 := by unfold η; field_simp
        nlinarith only [hEq, hη]
      have hQuad : B^2 * ((m : ℝ) * σ) ≤ ε / 4 := by
        have hEq : (B^2 * (m : ℝ) + 1) * σ = ε / 4 := by unfold σ; field_simp
        nlinarith only [hEq, hσ]
      have hT : ‖∑ i, H j x i * X j x i * (H j x i)⁻¹‖ ≤ ε / 4 + ε / 4 := by
        refine hBnd.trans (add_le_add ?_ ?_)
        · exact (mul_le_mul_of_nonneg_left hRaw (by positivity)).trans hLin
        · exact (mul_le_mul_of_nonneg_left hS (sq_nonneg _)).trans hQuad
      exact (not_lt_of_ge (hT.trans (by linarith))) hx
    calc
      _ ≤ (μ j).real ((R ∪ Bad j) ∪ ⋃ t, E j t) := measureReal_mono hSub
      _ ≤ (μ j).real R + (μ j).real (Bad j) + ∑ t, (μ j).real (E j t) :=
        (measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le _))
      _ < p := by
        have hR : (μ j).real R ≤ p / 4 := hj
        linarith only [hR, hG'.1, hE', hp]

end NHBandPoisson
