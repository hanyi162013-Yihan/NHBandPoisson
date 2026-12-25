module

public import NHBandPoisson.CrossoverSourceCompactMatrixSubarc
public import NHBandPoisson.CrossoverSourceCompactMaskedConcentration

/-! Matrix-valued finite-range tests on arbitrary deterministic compact
bridge subsets concentrate around the exact independent-block mean. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 3000000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactMaskedMatrix_gt
    (k N : ℕ) (l : ℕ → ℕ) (t a : ℕ → ℝ) (ht : ∀ j, 0 < t j) {T : ℝ} (hT : 0 < T)
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun j ↦ (l j + 1 : ℝ) * (a j)^2) atTop (𝓝 0))
    (A : ∀ j, Fin (l j + 1) → Bool) (F : ℕ → (Fin (N + 1) → G[k]) → M[k])
    (hF : ∀ j, Measurable (F j)) {B : ℝ} :
    let P j := Measure.pi (fun _ : Fin (N + 1) ↦ H[k].withDensity (ginibreSpectralHeatKernel k (t j)))
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let f (i b : Fin k) (s : Fin 2) (j : ℕ) (x : Fin (N + 1) → G[k]) :=
      crossoverSourceComplexReadout s (F j x i b)
    let M (j : ℕ) := Matrix.of (fun i b ↦ (⟨∫ x, f i b 0 j x ∂P j, ∫ x, f i b 1 j x ∂P j⟩ : ℂ))
    let Y j (x : Fin (l j + 1) → G[k]) := if h : N + 1 ≤ l j + 1 then
      a j • ∑ i : Fin (l j + 1), if A j i = true then
        F j (x ∘ ginibreCyclicWindowIndex h i) - M j else 0
      else 0
    (∀ᶠ j in atTop, ∀ i b s, MemLp (f i b s j) 2 (P j) ∧ variance (f i b s j) (P j) ≤ B) →
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖Y j x‖}) atTop (𝓝 0) := by
  intro P ν f M Y hMoment ε hε
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  let J := Fin k × Fin k × Fin 2
  let E (j : ℕ) (p : J) : Set (Fin (l j + 1) → G[k]) :=
    {x | ε / 2 < |crossoverSourceComplexReadout p.2.2 (Y j x p.1 p.2.1)|}
  have hMean (j : ℕ) (i b : Fin k) (s : Fin 2) :
      crossoverSourceComplexReadout s (M j i b) = ∫ x, f i b s j x ∂P j := by
    fin_cases s <;> simp [M, crossoverSourceComplexReadout]
  have hCoord (p : J) : Tendsto (fun j ↦ (ν j).real (E j p)) atTop (𝓝 0) := by
    let g (j : ℕ) := f p.1 p.2.1 p.2.2 j
    have hg (j : ℕ) : Measurable (g j) := by
      apply (crossoverSourceComplexReadout _).continuous.measurable.comp
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (hF j))
    have h := tendsto_measureReal_abs_crossoverSourceCompactMasked_centered_gt k N l t a ht hT hTime hl
      hScale A g hg (hMoment.mono fun j hj ↦ hj _ _ _) (ε / 2) (half_pos hε)
    apply h.congr'
    filter_upwards [hl.eventually_ge_atTop N] with j hj
    congr 1
    ext x
    have hFit : N + 1 ≤ l j + 1 := by omega
    have hh : crossoverSourceComplexReadout p.2.2 (Y j x p.1 p.2.1) =
        a j * ∑ i : Fin (l j + 1), (if A j i = true then
          crossoverCyclicBlockScore hFit (g j) x i - ∫ z, g j z ∂P j else 0) := by
      simp only [Y, dite_eq_left hFit, Matrix.smul_apply, Matrix.sum_apply, map_smul, map_sum, smul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp only [Matrix.sub_apply, map_sub, hMean, g, f, crossoverCyclicBlockScore,
        Matrix.zero_apply, map_zero]
    simp [E, hh, P, hFit]
  have hSum : Tendsto (fun j ↦ ∑ p : J, (ν j).real (E j p)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset J) (fun p _ ↦ hCoord p)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_) hSum
  have hSub : {x | ε < ‖Y j x‖} ⊆ ⋃ p : J, E j p := by
    intro x hx
    by_contra h
    have hOut (p : J) : x ∉ E j p := fun hx' ↦ h (mem_iUnion_of_mem p hx')
    have hBound : ‖Y j x‖ ≤ ε := (Matrix.norm_le_iff hε.le).mpr fun i b ↦ by
      have h₁ : |(Y j x i b).re| ≤ ε / 2 := le_of_not_gt (by
        simpa [E, crossoverSourceComplexReadout] using hOut (i,b,0))
      have h₂ : |(Y j x i b).im| ≤ ε / 2 := le_of_not_gt (by
        simpa [E, crossoverSourceComplexReadout] using hOut (i,b,1))
      exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε))
    exact (not_lt_of_ge hBound) hx
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)

end NHBandPoisson
