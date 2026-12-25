module

public import NHBandPoisson.PeriodicSampledAnchorVagueObservation
public import NHBandPoisson.PlanarPoissonWindowCounts

/-! The ordered Poisson points with their marks enumerate exactly the
atoms of the corresponding whole-plane vague observation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric Function
open scoped Classical CompactlySupported ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson.MarkedPoissonSample

open LocallyFiniteBorelObservation

theorem sampledAnchorProfileAtoms_eq_sum_radial (x : State)
    (hInj : Injective (PlanarPoissonSample.radialLabel (forgetLocations x)))
    (hRange : range (PlanarPoissonSample.radialLabel (forgetLocations x)) =
      {p | p.2 < (x p.1).1}) :
    sampledAnchorProfileAtoms x =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1)) := by
  let label := PlanarPoissonSample.radialLabel (forgetLocations x)
  let f (q : ℕ) : {p : ℕ × ℕ // p.2 < (x p.1).1} :=
    ⟨label q, by
      change label q ∈ {p | p.2 < (x p.1).1}
      rw [← hRange]
      exact mem_range_self q⟩
  have hfI : Injective f := fun _ _ h ↦ hInj (congrArg Subtype.val h)
  have hfS : Surjective f := by
    intro p
    have hp : p.val ∈ range label := hRange.symm ▸ p.property
    obtain ⟨q, hq⟩ := hp
    exact ⟨q, Subtype.ext hq⟩
  let e := (Equiv.ofBijective f ⟨hfI, hfS⟩).trans
    (PlanarPoissonSample.activeLabelsEquiv (forgetLocations x)).symm
  ext B hB
  have hM := isProperMap_sampledAnchorProfilePoint.continuous.measurable
  rw [sampledAnchorProfileAtoms, Measure.map_apply hM hB, atoms,
    Measure.sum_apply _ (hM hB), Measure.sum_apply _ hB]
  let g (m : ℕ) (b : Bool) (j : Fin (x m).1) : ℝ≥0∞ :=
    Measure.dirac (b, (((x m).2 j.val).1.val, ((x m).2 j.val).2), circleZeroProfileMark) B
  calc
    _ = ∑' m, ∑ b : Bool, ∑ j : Fin (x m).1, g m b j := by
      congrm ∑' m, ?_
      change (∑ i : Bool × Fin (x m).1, Measure.dirac
        (i.1, (((x m).2 i.2.val).1.val, ((x m).2 i.2.val).2)))
        (sampledAnchorProfilePoint ⁻¹' B) = _
      rw [Measure.finsetSum_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Measure.map_apply hM hB, Measure.map_dirac' hM]
      rfl
    _ = ∑' m, ∑' i : Bool × Fin (x m).1, g m i.1 i.2 := by
      simp_rw [tsum_fintype, Fintype.sum_prod_type]
    _ = ∑' i : (Σ m : ℕ, Bool × Fin (x m).1), g i.1 i.2.1 i.2.2 :=
      (ENNReal.tsum_sigma' (fun i : (Σ m : ℕ, Bool × Fin (x m).1) ↦ g i.1 i.2.1 i.2.2)).symm
    _ = ∑' i : Bool × ℕ, g (e i.2).1 i.1 (e i.2).2 := by
      let E : Bool × ℕ ≃ (Σ m : ℕ, Bool × Fin (x m).1) :=
        (Equiv.prodCongr (Equiv.refl Bool) e).trans
          ⟨fun i ↦ ⟨i.2.1, i.1, i.2.2⟩, fun i ↦ (i.2.1, ⟨i.1, i.2.2⟩),
            fun i ↦ by cases i; rfl, fun i ↦ by cases i; rfl⟩
      exact (E.tsum_eq (fun i ↦ g i.1 i.2.1 i.2.2)).symm
    _ = _ := rfl

theorem ae_sampledAnchorProfileAtoms_eq_sum_radial :
    ∀ᵐ x ∂law, sampledAnchorProfileAtoms x =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1)) := by
  have hRank := ae_of_ae_map measurable_forgetLocations.aemeasurable
    (map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_radialLabel_strictMono_and_range)
  filter_upwards [hRank] with x hx
  refine sampledAnchorProfileAtoms_eq_sum_radial x (fun i j h ↦ ?_) hx.2
  exact hx.1.injective (congrArg (PlanarPoissonSample.labelRadius (forgetLocations x)) h)

theorem exists_radius_lt_nearestMarkedPoint (x : State)
    (hOrder : StrictMono (fun j ↦ ‖(nearestMarkedPoint x j).1‖))
    (hAtoms : PlanarPoissonSample.atoms (forgetLocations x) =
      Measure.sum (fun j : ℕ ↦ Measure.dirac (nearestMarkedPoint x j).1))
    (R : ℝ) :
    ∃ q : ℕ, R < ‖(nearestMarkedPoint x q).1‖ := by
  obtain ⟨q, hq⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded (forgetLocations x)
    (B := ball (0 : ℂ) (R + 1)) measurableSet_ball isBounded_ball
  exact ⟨q, (lt_add_one R).trans_le
    ((PlanarPoissonSample.le_radialSpectralPoint_norm_iff_atoms_ball_le _ hOrder hAtoms q (R + 1)).mpr hq.le)⟩

theorem testIntegral_sampledAnchorProfileConfiguration_eq_prefix (x : State)
    (hAtoms : sampledAnchorProfileAtoms x =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1)))
    (q : ℕ) (f : C_c(SampledAnchorProfilePoint, ℝ))
    (hf : ∀ b j, q ≤ j → f (b, poissonOrderedSampledAnchorProfiles x j b) = 0) :
    testIntegral f (sampledAnchorProfileConfiguration x) =
      ∑ b : Bool, ∑ j ∈ Finset.range q, f (b, poissonOrderedSampledAnchorProfiles x j b) := by
  let p (i : Bool × ℕ) : SampledAnchorProfilePoint := (i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1)
  have hI : Integrable f (sampledAnchorProfileAtoms x) := f.integrable
  rw [hAtoms] at hI
  change (∫ y, f y ∂sampledAnchorProfileAtoms x) = _
  rw [hAtoms, integral_sum_measure hI]
  simp_rw [integral_dirac]
  have hZero (i : Bool × ℕ) (hi : i ∉ (Finset.univ : Finset Bool) ×ˢ Finset.range q) :
      f (p i) = 0 := by
    apply hf
    simpa using hi
  change (∑' i : Bool × ℕ, f (p i)) = _
  rw [tsum_eq_sum hZero, Finset.sum_product]

end NHBandPoisson.MarkedPoissonSample
