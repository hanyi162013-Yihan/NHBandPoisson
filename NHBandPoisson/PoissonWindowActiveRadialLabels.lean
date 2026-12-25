module

public import NHBandPoisson.PlanarPoissonWindowState
public import NHBandPoisson.PoissonNearestWindowReadout

/-! The active labels of an enumerated Poisson window are precisely its
radial spectral points in that window, counted with their multiplicity. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson.FinitePlanarPoisson

theorem exists_active_label_of_pos_configuration_singleton (p : State) (w : ℂ)
    (h : 0 < (configuration p).measure {w}) :
    ∃ i : (Finset.range p.1 : Set ℕ), p.2 i.val = w := by
  classical
  by_contra! hn
  rw [measure_configuration, Measure.finsetSum_apply] at h
  have hZero (i : ℕ) (hi : i ∈ Finset.range p.1) : Measure.dirac (p.2 i) {w} = 0 :=
    by rw [Measure.dirac_apply' _ (measurableSet_singleton w)]; simp [hn ⟨i, hi⟩]
  rw [Finset.sum_eq_zero hZero] at h
  exact (lt_irrefl 0) h

theorem pos_configuration_singleton_of_active_label (p : State) (i : (Finset.range p.1 : Set ℕ)) :
    0 < (configuration p).measure {p.2 i.val} := by
  classical
  rw [measure_configuration, Measure.finsetSum_apply]
  have hLe : Measure.dirac (p.2 i.val) {p.2 i.val} ≤
      ∑ j ∈ Finset.range p.1, Measure.dirac (p.2 j) {p.2 i.val} :=
    Finset.single_le_sum (f := fun j : ℕ ↦ Measure.dirac (p.2 j) {p.2 i.val}) (fun _ _ ↦ zero_le) i.property
  rw [Measure.dirac_apply_of_mem (mem_singleton _)] at hLe
  exact zero_lt_one.trans_le hLe

theorem measure_configuration_eq_card_activeLabels (p : State) {B : Set ℂ} (hB : MeasurableSet B) :
    (configuration p).measure B =
      (Nat.card {i : (Finset.range p.1 : Set ℕ) // p.2 i.val ∈ B} : ℝ≥0∞) := by
  classical
  change (∑ i : (Finset.range p.1 : Set ℕ), Measure.dirac (p.2 i.val)) B = _
  rw [Measure.finsetSum_apply, Nat.card_eq_fintype_card]
  simp_rw [Measure.dirac_apply' _ hB, Set.indicator_apply, Pi.one_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Fintype.card_subtype]

end NHBandPoisson.FinitePlanarPoisson

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson

theorem exists_radialSpectralPoint_eq_of_activeWindowLabel (x : State)
    (hAtoms : atoms x = Measure.sum (fun q : ℕ ↦ Measure.dirac (radialSpectralPoint x q)))
    (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (hSub : B ⊆ ball (0 : ℂ) k)
    (i : (Finset.range (boundedWindowState k B x).1 : Set ℕ)) :
    ∃ q, radialSpectralPoint x q = (boundedWindowState k B x).2 i.val := by
  classical
  let p := boundedWindowState k B x
  let w := p.2 i.val
  have hPos := pos_configuration_singleton_of_active_label p i
  rw [configuration_boundedWindowState k hB hSub] at hPos
  change 0 < (atoms x).restrict B {w} at hPos
  have hPos' : 0 < atoms x {w} := hPos.trans_le (Measure.restrict_le_self _)
  rw [hAtoms, Measure.sum_apply _ (measurableSet_singleton _)] at hPos'
  by_contra! hn
  have hZero (q : ℕ) : Measure.dirac (radialSpectralPoint x q) {w} = 0 :=
    by
      have hne : radialSpectralPoint x q ≠ w := hn q
      rw [Measure.dirac_apply' _ (measurableSet_singleton w)]
      simp [hne]
  rw [show (∑' j, Measure.dirac (radialSpectralPoint x j) {w}) = 0 by simp only [hZero, tsum_zero]] at hPos'
  exact (lt_irrefl 0) hPos'

theorem exists_activeWindowLabel_radialSpectralPoint (x : State)
    (hAtoms : atoms x = Measure.sum (fun q : ℕ ↦ Measure.dirac (radialSpectralPoint x q)))
    (k q : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (hSub : B ⊆ ball (0 : ℂ) k)
    (hMem : radialSpectralPoint x q ∈ B) :
    ∃ i : (Finset.range (boundedWindowState k B x).1 : Set ℕ),
      (boundedWindowState k B x).2 i.val = radialSpectralPoint x q := by
  apply exists_active_label_of_pos_configuration_singleton
  rw [configuration_boundedWindowState k hB hSub]
  let w := radialSpectralPoint x q
  change 0 < (atoms x).restrict B {w}
  have hInter : ({w} : Set ℂ) ∩ B = {w} := inter_eq_left.mpr (singleton_subset_iff.mpr hMem)
  rw [Measure.restrict_apply (measurableSet_singleton _), hInter, hAtoms,
    Measure.sum_apply _ (measurableSet_singleton _)]
  have hLe := ENNReal.le_tsum (f := fun j ↦ Measure.dirac (radialSpectralPoint x j) {w}) q
  rw [Measure.dirac_apply_of_mem (mem_singleton w)] at hLe
  exact zero_lt_one.trans_le hLe

theorem finiteStrictRank_activeBallLabel_eq_radialRank (x : State)
    (hOrder : StrictMono (fun j ↦ ‖radialSpectralPoint x j‖))
    (hAtoms : atoms x = Measure.sum (fun q : ℕ ↦ Measure.dirac (radialSpectralPoint x q)))
    (k q : ℕ) (hq : ‖radialSpectralPoint x q‖ < k)
    (i : (Finset.range (boundedWindowState k (ball (0 : ℂ) k) x).1 : Set ℕ))
    (hi : (boundedWindowState k (ball (0 : ℂ) k) x).2 i.val = radialSpectralPoint x q) :
    finiteStrictRank (fun j : (Finset.range (boundedWindowState k (ball (0 : ℂ) k) x).1 : Set ℕ) ↦
      ‖(boundedWindowState k (ball (0 : ℂ) k) x).2 j.val‖) i = q := by
  classical
  let B := ball (0 : ℂ) (k : ℝ)
  let p := boundedWindowState k B x
  let C := ball (0 : ℂ) ‖radialSpectralPoint x q‖
  have hSub : C ⊆ B := ball_subset_ball hq.le
  have hRead := measure_configuration_eq_card_activeLabels p (B := C) measurableSet_ball
  rw [configuration_boundedWindowState k measurableSet_ball (Subset.rfl : B ⊆ B)] at hRead
  change (atoms x).restrict B C = _ at hRead
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hSub,
    atoms_ball_radialSpectralPoint_eq_rank x hOrder hAtoms q] at hRead
  change Fintype.card {j : (Finset.range p.1 : Set ℕ) // ‖p.2 j.val‖ < ‖p.2 i.val‖} = q
  have hi' : p.2 i.val = radialSpectralPoint x q := hi
  have hEquiv : {j : (Finset.range p.1 : Set ℕ) // ‖p.2 j.val‖ < ‖p.2 i.val‖} ≃
      {j : (Finset.range p.1 : Set ℕ) // p.2 j.val ∈ C} :=
    Equiv.subtypeEquivRight fun j ↦ by simpa only [C, mem_ball, dist_zero_right, hi']
  rw [Fintype.card_congr hEquiv]
  rw [Nat.card_eq_fintype_card] at hRead
  exact_mod_cast hRead.symm

end NHBandPoisson.PlanarPoissonSample
