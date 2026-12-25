module

public import NHBandPoisson.CrossoverTubeProbability

/-! Finite domination by terms that vanish in probability works
for the changing spaces of the critical mesh. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measure_crossoverFiniteErrors
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {I : Type*} (T : Finset I) (F : ∀ n, Ω n → ℝ) (E : ∀ n, I → Ω n → ℝ)
    (hBound : ∀ᶠ n in atTop, ∀ x, F n x ≤ ∑ j ∈ T, E n j x)
    (hE : ∀ j ∈ T, ∀ a : ℝ, 0 < a →
      Tendsto (fun n ↦ μ n {x | a ≤ E n j x}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n {x | ε ≤ F n x}) atTop (𝓝 0) := by
  let d := ε / (T.card + 1 : ℝ)
  have hd : 0 < d := div_pos hε (by positivity)
  have hCard : (T.card : ℝ) * d < ε := by
    unfold d
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [hε]
  have hMajor : Tendsto (fun n ↦ ∑ j ∈ T, μ n {x | d ≤ E n j x}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum T (fun j hj ↦ hE j hj d hd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hBound] with n hn
  refine (measure_mono ?_).trans (measure_biUnion_finset_le T _)
  intro x hx
  have hCover : ∃ j ∈ T, d ≤ E n j x := by
    by_contra! h
    have hSum : (∑ j ∈ T, E n j x) ≤ (T.card : ℝ) * d := by
      calc
        _ ≤ ∑ _ ∈ T, d := Finset.sum_le_sum fun j hj ↦ (h j hj).le
        _ = _ := by simp [nsmul_eq_mul]
    exact (not_le.mpr hCard) ((show ε ≤ F n x from hx).trans ((hn x).trans hSum))
  obtain ⟨j, hj, hz⟩ := hCover
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hz⟩⟩

end NHBandPoisson
