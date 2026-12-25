module

public import NHBandPoisson.GridWindowFamilyPoissonMatching
public import NHBandPoisson.MatchingConfigurationCongruence
public import NHBandPoisson.WindowObservableSymmDiff

/-! A coupling for a family of windows also works for perturbed
windows unless one of the two samples hits the changed region. -/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal symmDiff

namespace NHBandPoisson

open FinitePlanarPoisson

theorem PlanarPoissonSample.measureReal_atoms_nonzero_le_area {E : Set ℂ}
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) :
    law.real {x | atoms x E ≠ 0} ≤ volume.real E := by
  have hEFin := (boundedWindow_volume_lt_top hEb).ne
  let B := {x : State | atoms x E ≠ 0}
  have hB : MeasurableSet B := (measurable_atoms_apply hE (measurableSet_singleton 0)).compl
  rw [measureReal_def,measureReal_def,← lintegral_atoms_apply hE]
  apply ENNReal.toReal_mono (by rwa [lintegral_atoms_apply hE])
  rw [← lintegral_indicator_one hB]
  apply lintegral_mono
  intro x
  by_cases hx : x∈B
  · rw [indicator_of_mem hx,Pi.one_apply]
    obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x hE hEb
    have hn₀ : n≠0 := by
      intro he
      exact hx (by rw [hn,he,Nat.cast_zero])
    change 1 ≤ atoms x E
    rw [hn]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₀
  · rw [indicator_of_notMem hx]
    exact bot_le

theorem measureReal_scaledBandWindowCount_nonzero_le_mean {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    μ.real {A | scaledBandWindowCount s z E A ≠ 0} ≤ ∫ A,(scaledBandWindowCount s z E A:ℝ) ∂μ := by
  have hI := integrable_scaledBandWindowCount_real μ s z hE
  have he (A : BandMatrix W L) : |(scaledBandWindowCount s z E A:ℝ)-0| = (scaledBandWindowCount s z E A:ℝ) := by
    rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg _)]
  have hI' : Integrable (fun A ↦ |(scaledBandWindowCount s z E A:ℝ)-((fun _ : BandMatrix W L ↦ (0:ℕ)) A:ℝ)|) μ := by
    simpa only [Nat.cast_zero,he] using hI
  have h := measureReal_natDisagreement_le_integral_abs μ (measurable_scaledBandWindowCount s z hE)
    measurable_const hI'
  simpa only [Nat.cast_zero,he] using h

theorem FullPlanarWindowFamilyPoissonMatching.of_family_symmDiff
    {W L : ℕ} {I : Type*} {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ] {s : ℝ} {z : ℂ}
    {B D : I → Set ℂ} {k : ℕ} {r ε : ℝ}
    (hMatch : FullPlanarWindowFamilyPoissonMatching μ s z D k r ε)
    (hB : ∀ i,MeasurableSet (B i)) (hD : ∀ i,MeasurableSet (D i))
    (hBk : ∀ i,B i ⊆ ball (0:ℂ) k) (hDk : ∀ i,D i ⊆ ball (0:ℂ) k)
    {E : Set ℂ} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (hSub : ∀ i,B i ∆ D i ⊆ E) :
    FullPlanarWindowFamilyPoissonMatching μ s z B k r
      (ε+((∫ A,(scaledBandWindowCount s z E A:ℝ) ∂μ)+volume.real E)) := by
  obtain ⟨γ,hfst,hsnd,hProb⟩ := hMatch
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).mp (hfst.symm ▸ inferInstanceAs (IsProbabilityMeasure μ))
  let BadMatrix := {A : BandMatrix W L | scaledBandWindowCount s z E A ≠ 0}
  let BadPoisson := {q | PlanarPoissonSample.atoms q E ≠ 0}
  let Bad : Set (BandMatrix W L × PlanarPoissonSample.State) :=
    (Prod.fst ⁻¹' BadMatrix) ∪ (Prod.snd ⁻¹' BadPoisson)
  have hBadMatrix : MeasurableSet BadMatrix :=
    (measurable_scaledBandWindowCount s z hE (measurableSet_singleton 0)).compl
  have hBadPoisson : MeasurableSet BadPoisson :=
    (PlanarPoissonSample.measurable_atoms_apply hE (measurableSet_singleton 0)).compl
  have hBad : γ.real Bad ≤ (∫ A,(scaledBandWindowCount s z E A:ℝ) ∂μ)+volume.real E := by
    refine (measureReal_union_le (Prod.fst ⁻¹' BadMatrix) (Prod.snd ⁻¹' BadPoisson)).trans ?_
    have h₁ : γ.real (Prod.fst ⁻¹' BadMatrix) = μ.real BadMatrix := by
      rw [← hfst,measureReal_def,measureReal_def,Measure.map_apply measurable_fst hBadMatrix]
    have h₂ : γ.real (Prod.snd ⁻¹' BadPoisson) = PlanarPoissonSample.law.real BadPoisson := by
      rw [← hsnd,measureReal_def,measureReal_def,Measure.map_apply measurable_snd hBadPoisson]
    rw [h₁,h₂]
    exact add_le_add (measureReal_scaledBandWindowCount_nonzero_le_mean μ s z hE)
      (PlanarPoissonSample.measureReal_atoms_nonzero_le_area hE hEb)
  let Good (U : I → Set ℂ) := {p : BandMatrix W L × PlanarPoissonSample.State | ∀ i,
    MatchesWithin r (windowState (U i) (fun j ↦ (s:ℂ)*(orderedEigenvalues p.1 j-z)))
      (PlanarPoissonSample.boundedWindowState k (U i) p.2)}
  have hIn : Good D ⊆ Good B ∪ Bad := by
    intro p hp
    by_cases hb : p∈Bad
    · exact Or.inr hb
    left
    intro i
    let x := fun j ↦ (s:ℂ)*(orderedEigenvalues p.1 j-z)
    let m := (PlanarVagueMeasure.ofFinite x).measure
    have hm : m E = 0 := by
      have h₀ : scaledBandWindowCount s z E p.1 = 0 := by
        by_contra hn
        exact hb (Or.inl hn)
      change (PlanarVagueMeasure.ofFinite x).measure E = 0
      rw [measure_ofFinite_eq_windowCount x hE]
      change (scaledBandWindowCount s z E p.1:ℝ≥0∞)=0
      rw [h₀,Nat.cast_zero]
    have hq : PlanarPoissonSample.atoms p.2 E=0 := by
      by_contra hn
      exact hb (Or.inr hn)
    have hAeq : configuration (windowState (B i) x) = configuration (windowState (D i) x) := by
      apply PlanarVagueMeasure.ext_measure
      rw [measure_configuration_windowState_eq_restrict (B i) (hB i),
        measure_configuration_windowState_eq_restrict (D i) (hD i)]
      exact Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp (measure_mono_null (hSub i) hm))
    have hPeq : configuration (PlanarPoissonSample.boundedWindowState k (D i) p.2) =
        configuration (PlanarPoissonSample.boundedWindowState k (B i) p.2) := by
      rw [PlanarPoissonSample.configuration_boundedWindowState k (hB i) (hBk i),
        PlanarPoissonSample.configuration_boundedWindowState k (hD i) (hDk i)]
      apply PlanarVagueMeasure.ext_measure
      exact Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp (measure_mono_null (hSub i) hq)).symm
    exact (hp i).congr_configuration hAeq hPeq
  have hComp : γ.real (Good D) ≤ γ.real (Good B)+γ.real Bad :=
    (measureReal_mono hIn (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hProb' : 1-ε ≤ γ.real (Good D) := hProb
  refine ⟨γ,hfst,hsnd,?_⟩
  change 1-(ε+(_+_)) ≤ γ.real (Good B)
  linarith only [hComp,hProb',hBad]

end NHBandPoisson
