module

public import NHBandPoisson.ExpandedGinibreRate
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! Theorem 1.6 in the expanded paper. The convergence of the restricted
laws is uniform in the bulk center for every bounded Borel set, including
sets whose boundaries have positive area. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {W L : ℕ → ℕ} {δ : ℝ}

theorem expanded_ginibre_moving_center (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 3 ≤ L n)
    (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, a n ∈ bulk δ) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (a n)) atTop (𝓝 ginibreReferenceLaw) := by
  classical
  let a' (n : ℕ) := if a n ∈ bulk δ then a n else 0
  have ha' (n : ℕ) : a' n ∈ bulk δ := by
    unfold a'
    split_ifs with h
    · exact h
    · change ‖(0:ℂ)‖^2 ≤ 1-δ
      simpa using sub_nonneg.mpr hδ'
  refine (theorem1_5_ringGinibreReferenceLaw (W:=W) (L:=L) hδ hδ' hWide hL a' ha').congr' ?_
  filter_upwards [ha] with n hn
  simp only [a',ite_eq_left hn,ginibreUnfoldingScale]

theorem expanded_ginibre_window_tv (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 3 ≤ L n) {B : Set ℂ} (hB : MeasurableSet B)
    (hBound : Bornology.IsBounded B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ,
      tvDist ((scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
        ((ginibreReferenceLaw : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)) < ε := by
  have h := theorem1_5_ringGinibreReferenceVariation (W:=W) (L:=L)
    hδ hδ' hWide hL hB hBound (half_pos hε)
  filter_upwards [h] with n hn a ha
  let P := (scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
    (ginibreUnfoldingScale (W n) (L n)) a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)
  let Q := (ginibreReferenceLaw : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)
  obtain ⟨S,hS⟩ := exists_isHahnDecomposition P Q
  change tvDist P Q < ε
  rw [hS.tvDist_eq]
  have h₁ : -(ε/2) < P.real S - Q.real S := (abs_lt.mp (hn a ha S hS.measurableSet)).1
  have h₂ : P.real Sᶜ - Q.real Sᶜ < ε/2 := (abs_lt.mp (hn a ha Sᶜ hS.measurableSet.compl)).2
  linarith only [h₁,h₂]

/-- Theorem 1.6. For N = WL, wide bands give the infinite Ginibre law,
uniform total variation convergence on bounded windows, and the error
C √N / W for the continuous quotients in (1.3). The undivided error
carries the additional squared Vandermonde factor. -/
theorem expanded_theorem1_6 (hδ : 0 < δ) (hδ' : δ < 1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 4 ≤ L n) :
    HasGinibreWindowLaws ginibreReferenceLaw ∧
    (∀ a : ℕ → ℂ, (∀ᶠ n in atTop, a n ∈ bulk δ) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (a n)) atTop (𝓝 ginibreReferenceLaw)) ∧
    (∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ a ∈ bulk δ,
        tvDist ((scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
          (Real.sqrt ((W n*L n:ℕ):ℝ)) a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
          ((ginibreReferenceLaw : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)) < ε) ∧
    (∀ k : ℕ, 0 < k → ∀ R ≥ 0, ∃ C > 0, ∀ᶠ n in atTop,
      ExpandedGinibreCorrelations (W n) (L n) k δ R C) := by
  have hL' : ∀ᶠ n in atTop, 3 ≤ L n := hL.mono fun _ hn ↦ by omega
  exact ⟨hasGinibreWindowLaws_ginibreReferenceLaw,
    expanded_ginibre_moving_center hδ hδ'.le hWide hL',
    fun _ hB hBound _ hε ↦ expanded_ginibre_window_tv hδ hδ'.le hWide hL' hB hBound hε,
    expanded_ginibre_correlations hδ hδ'.le hWide hL'⟩

end NHBandPoisson
