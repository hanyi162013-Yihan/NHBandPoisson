module

public import ExpandedCrossover
public import NHBandPoisson.Definition19Correspondence
public import NHBandPoisson.Definition19Heat
public import NHBandPoisson.Definition19HeatGenerator
public import NHBandPoisson.Definition19SourceBridge

/-! Theorem 1.8(a) with the iterated bridge expression of Definition 1.9
in the density and its continuous quotient. Write the positive order as
k = j+1, so the result includes k = 1 without a separate case. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

/-- The actual bridge integral is real. Its real part divided by the
orbital constant gives the continuous quotient even at a repeated tuple. -/
theorem expanded_definition1_9 (j : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    let C := definition19Correlation j hσ
    let Z := Real.pi^(j+1) * ∏ i : Fin (j+1), (i.val.factorial : ℝ)
    (∀ x, crossoverCenterCanonicalLimit j hσ x = C x) ∧
    (∀ x, (↑(C x).re : ℂ) = C x) ∧
    Continuous C ∧
    (∀ x, crossoverCenterCanonicalFactorialDensity j hσ x =
      squaredVandermonde x * (C x).re / Z) := by
  intro C Z
  refine ⟨definition19_correspondence j hσ, definition19_real j hσ, ?_, ?_⟩
  · have h := Complex.continuous_ofReal.comp (continuous_crossoverCenterCanonicalLimit_re j hσ)
    refine h.congr ?_
    intro x
    exact (congrArg (fun z : ℂ ↦ (↑z.re : ℂ)) (definition19_correspondence j hσ x)).trans
      (definition19_real j hσ x)
  · intro x
    unfold C
    rw [← definition19_correspondence]
    rfl

/-- The moving-bulk limit at time σ = τ/(1−|a₀|²), written with the
integral of Definition 1.9. The third conclusion gives the law in
total variation on any bounded Borel window. -/
theorem expanded_theorem1_8a_bridge {τ : ℝ} (hτ : 0 < τ) (W L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) (hL : Tendsto L atTop atTop)
    (hA : Tendsto (fun n ↦ (L n:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (a : ℕ → ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖ < 1) (ha : Tendsto a atTop (𝓝 a₀)) :
    ∃ hσ : 0 < τ/(1-‖a₀‖^2),
      (∀ j : ℕ,
        let C := definition19Correlation j hσ
        let Z := Real.pi^(j+1) * ∏ i : Fin (j+1), (i.val.factorial : ℝ)
        TendstoLocallyUniformly (fun n ↦ ringGinibreSchurDensity (W n) (L n) (j+1) (a n))
          (fun x ↦ squaredVandermonde x * (C x).re / Z) atTop ∧
        TendstoLocallyUniformly (fun n ↦ ringGinibreSchurDividedDensity (W n) (L n) (j+1) (a n))
          (fun x ↦ (C x).re / Z) atTop ∧ Continuous C) ∧
      ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun n ↦ crossoverWindowDistance B
          (scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
            (Real.sqrt ((W n*L n:ℕ):ℝ)) (a n))
          (crossoverFiniteTimeLaw (τ/(1-‖a₀‖^2)))) atTop (𝓝 0) := by
  obtain ⟨hσ,hρ,hlaw⟩ := expanded_theorem1_8.critical τ hτ W L hW hL hA a a₀ ha₀ ha
  refine ⟨hσ,?_,hlaw⟩
  intro j C Z
  obtain ⟨he,_,hc,hd⟩ := expanded_definition1_9 j hσ
  obtain ⟨hf,hg,_⟩ := hρ j
  rw [funext hd] at hf
  rw [funext he] at hg
  exact ⟨hf,hg,hc⟩

end NHBandPoisson
