module

public import NHBandPoisson.PinnedRingGibbsBoundedWidthTightness

/-! The finite Cauchy–Schwarz comparisons commute with the continuous
interpolated ring path readout. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_eventually_integral_pinnedRingGibbsInterpolatedPathLaw_comp_of_boundedWidth
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ B) :
    ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let P := (((pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map
          (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))) :
            Measure C(unitInterval, ℝ))
        let Q := (quadraticRingInterpolatedPathLaw (min (q n) (1 - δ)) (W n) (k n + 1) :
          Measure C(unitInterval, ℝ))
        ∀ ψ : C(unitInterval, ℝ) → ℝ, Measurable ψ → ∀ B : ℝ, 0 ≤ B → (∀ x, |ψ x| ≤ B) →
          |∫ x, ψ x ∂P| ≤ 2 * B * d n + C * Real.sqrt (∫ x, ψ x ^ 2 ∂Q) ∧
          |∫ x, ψ x ∂Q| ≤ C * Real.sqrt ((∫ x, ψ x ^ 2 ∂P) + 2 * B ^ 2 * d n) := by
  obtain ⟨C, hC, d, hd, hComp⟩ :=
    exists_eventually_integral_and_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_boundedWidth
      q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hB hScale hSlope
  refine ⟨C, hC, d, hd, ?_⟩
  filter_upwards [hComp, hBulk] with n hn hqB
  let T := ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ)))
  let P := pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)
  let Q := quadraticRingGaussianIncrementLaw (q n) (W n) (k n)
  dsimp only
  rw [min_eq_left hqB, ← quadraticRingGaussianIncrementLaw_map_path]
  intro ψ hψ B hB hψB
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  have hMap (R : ProbabilityMeasure (RingIncrements (k n + 1))) (g : C(unitInterval, ℝ) → ℝ)
      (hg : Measurable g) :
      (∫ f, g f ∂(R.map T : Measure C(unitInterval, ℝ))) =
        ∫ x, g (T x) ∂(R : Measure (RingIncrements (k n + 1))) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hT.aemeasurable hg.aestronglyMeasurable]
  change |∫ f, ψ f ∂(P.map T : Measure C(unitInterval, ℝ))| ≤
      2 * B * d n + C * Real.sqrt (∫ f, ψ f ^ 2 ∂(Q.map T : Measure C(unitInterval, ℝ))) ∧
    |∫ f, ψ f ∂(Q.map T : Measure C(unitInterval, ℝ))| ≤
      C * Real.sqrt ((∫ f, ψ f ^ 2 ∂(P.map T : Measure C(unitInterval, ℝ))) + 2 * B ^ 2 * d n)
  rw [hMap P ψ hψ, hMap Q ψ hψ, hMap P _ (hψ.pow_const 2), hMap Q _ (hψ.pow_const 2)]
  exact hn.1 (ψ ∘ T) (hψ.comp hT) B hB (fun x ↦ hψB (T x))

end NHBandPoisson
