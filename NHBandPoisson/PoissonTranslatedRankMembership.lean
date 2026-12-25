module

public import NHBandPoisson.PoissonTranslatedRadialOrder
public import NHBandPoisson.RadialRankWindowMembership
public import NHBandPoisson.TranslatedWindowFrontier

/-! Shell counts read Borel membership of the radial ranks around a
translated center, using the same anchor sample. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace NHBandPoisson.PlanarPoissonSample

theorem measure_translate_configuration_apply (a : ℂ) (p : State) {B : Set ℂ} (hB : MeasurableSet B) :
    (PlanarVagueMeasure.translate a (configuration p)).measure B = atoms p (translatedWindow a B) := by
  change ((atoms p).map (fun w : ℂ ↦ w - a)) B = _
  have hM : Measurable (fun w : ℂ ↦ w - a) := measurable_id.sub_const a
  rw [Measure.map_apply hM hB, translatedWindow_eq_preimage]

theorem borelWindowCount_translated_inter_of_isolating_rank
    (p : State) (a : ℂ)
    (hAtoms : (PlanarVagueMeasure.translate a (configuration p)).measure =
      Measure.sum (fun j ↦ Measure.dirac (translatedRadialSpectralPoint a p j)))
    {D B : Set ℂ} (hD : MeasurableSet D) (hB : MeasurableSet B) {q : ℕ}
    (hIso : ∀ j, translatedRadialSpectralPoint a p j ∈ D ↔ j = q) :
    borelWindowCount (translatedWindow a (D ∩ B)) p =
      if translatedRadialSpectralPoint a p q ∈ B then 1 else 0 := by
  let v := translatedRadialSpectralPoint a p
  have hTerm (j : ℕ) (hj : j ≠ q) : Measure.dirac (v j) (D ∩ B) = 0 := by
    rw [Measure.dirac_apply' _ (hD.inter hB)]
    exact indicator_of_notMem (fun h ↦ hj ((hIso j).mp h.1)) _
  unfold borelWindowCount
  rw [← measure_translate_configuration_apply a p (hD.inter hB), hAtoms, Measure.sum_apply _ (hD.inter hB)]
  change ⌊(∑' j : ℕ, Measure.dirac (v j) (D ∩ B)).toReal⌋₊ = _
  rw [tsum_eq_single q hTerm, Measure.dirac_apply' _ (hD.inter hB)]
  have hMem : v q ∈ D := (hIso q).mpr rfl
  change ⌊((D ∩ B).indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (v q)).toReal⌋₊ = if v q ∈ B then 1 else 0
  by_cases h : v q ∈ B <;> simp [hMem, h]

theorem eventually_translatedRankedReadout_mem_iff_of_shellCounts
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, LinearOrder (I n)]
    (x : ∀ n, I n → ℂ) (p : State) (a : ℂ)
    (hDim : Tendsto (fun n ↦ Fintype.card (I n)) atTop atTop)
    (hOrder : StrictMono (fun q ↦ ‖translatedRadialSpectralPoint a p q‖))
    (hAtoms : (PlanarVagueMeasure.translate a (configuration p)).measure =
      Measure.sum (fun j ↦ Measure.dirac (translatedRadialSpectralPoint a p j)))
    (hRank : Tendsto (fun n ↦ finiteRankedReadout (fun i ↦ ‖x n i‖) (x n) 0)
      atTop (𝓝 (translatedRadialSpectralPoint a p)))
    {B : Set ℂ} (hB : MeasurableSet B)
    (hShell : ∀ r : ℚ × ℚ, ∀ᶠ n in atTop,
      finitePointWindowCount (x n) (rationalRadialShell r) =
        borelWindowCount (translatedWindow a (rationalRadialShell r)) p)
    (hSub : ∀ r : ℚ × ℚ, ∀ᶠ n in atTop,
      finitePointWindowCount (x n) (rationalRadialShell r ∩ B) =
        borelWindowCount (translatedWindow a (rationalRadialShell r ∩ B)) p)
    (q : ℕ) :
    ∀ᶠ n in atTop, finiteRankedReadout (fun i ↦ ‖x n i‖) (x n) 0 q ∈ B ↔
      translatedRadialSpectralPoint a p q ∈ B := by
  obtain ⟨r, hIso⟩ := exists_rationalRadialShell_isolating_rank hOrder q
  let D := rationalRadialShell r
  have hD : IsOpen D := isOpen_rationalRadialShell r
  have hIn : translatedRadialSpectralPoint a p q ∈ D := (hIso q).mpr rfl
  have hOne := borelWindowCount_translated_inter_of_isolating_rank p a hAtoms hD.measurableSet MeasurableSet.univ hIso
  rw [inter_univ] at hOne
  simp only [mem_univ, ite_true] at hOne
  have hModel := borelWindowCount_translated_inter_of_isolating_rank p a hAtoms hD.measurableSet hB hIso
  filter_upwards [hShell r, hSub r, hDim.eventually_gt_atTop q,
    (tendsto_pi_nhds.mp hRank q).eventually (hD.mem_nhds hIn)] with n hS hSB hSize hInN
  obtain ⟨i, hi⟩ := exists_finiteRankedReadout_eq_point_of_lt_card (x n) hSize
  rw [hi] at hInN ⊢
  have hN := finitePointWindowCount_inter_of_count_one (B := B) (x n) i hInN (hS.trans hOne)
  have he := hN.symm.trans (hSB.trans hModel)
  by_cases hx : x n i ∈ B <;> by_cases hp : translatedRadialSpectralPoint a p q ∈ B <;> simp_all

end NHBandPoisson.PlanarPoissonSample
