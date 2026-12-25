module

public import NHBandPoisson.ProportionalBandPoissonLaw
public import NHBandPoisson.PlanarVagueBorelMass
public import NHBandPoisson.PoissonBorelWindowCountLimit

/-! Borel window counts after dilation are exactly the counts in the
preimages. This identifies the count law of each proportional process. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Function
open scoped ENNReal

namespace NHBandPoisson

variable {I : Type*}

def planarVagueWindowCountVector (B : I → Set ℂ) (p : PlanarVagueMeasure) (i : I) : ℕ :=
  ⌊(p.measure (B i)).toReal⌋₊

theorem measurable_planarVagueWindowCountVector (B : I → Set ℂ) (hB : ∀ i,MeasurableSet (B i)) :
    Measurable (planarVagueWindowCountVector B) :=
  Measurable.of_eval fun i ↦ (PlanarVagueMeasure.measurable_borelMass (hB i)).ennreal_toReal.nat_floor

theorem planarVagueWindowCountVector_dilate (r : Ioi (0:ℝ)) (B : I → Set ℂ)
    (hB : ∀ i,MeasurableSet (B i)) (p : PlanarVagueMeasure) :
    planarVagueWindowCountVector B (PlanarVagueMeasure.dilate r p)=
      planarVagueWindowCountVector (fun i ↦ (fun z : ℂ ↦ (r:ℝ) • z) ⁻¹' (B i)) p := by
  funext i
  change ⌊((p.measure.map (fun z : ℂ ↦ (r:ℝ) • z)) (B i)).toReal⌋₊=_
  rw [Measure.map_apply (measurable_const_smul _) (hB i)]
  rfl

theorem map_unitPlanarPoissonLaw_planarVagueWindowCountVector [Fintype I] (B : I → Set ℂ)
    (hB : ∀ i,MeasurableSet (B i)) :
    (unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)=
      PlanarPoissonSample.borelWindowCountVectorLaw B := by
  change (PlanarPoissonSample.law.map PlanarPoissonSample.configuration).map (planarVagueWindowCountVector B)=_
  rw [Measure.map_map (measurable_planarVagueWindowCountVector B hB)
    PlanarPoissonSample.continuous_configuration.measurable]
  rfl

theorem map_dilatedUnitPlanarPoissonLaw_planarVagueWindowCountVector [Fintype I]
    (r : Ioi (0:ℝ)) (B : I → Set ℂ) (hB : ∀ i,MeasurableSet (B i)) :
    (dilatedPlanarLaw r unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)=
      PlanarPoissonSample.borelWindowCountVectorLaw (fun i ↦ (fun z : ℂ ↦ (r:ℝ) • z) ⁻¹' (B i)) := by
  let U (i : I) := (fun z : ℂ ↦ (r:ℝ) • z) ⁻¹' (B i)
  change ((unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map (PlanarVagueMeasure.dilate r)).map
    (planarVagueWindowCountVector B)=_
  rw [Measure.map_map (measurable_planarVagueWindowCountVector B hB)
    (PlanarVagueMeasure.continuous_dilate_fixed r).measurable]
  have he : planarVagueWindowCountVector B ∘ PlanarVagueMeasure.dilate r=planarVagueWindowCountVector U :=
    funext (planarVagueWindowCountVector_dilate r B hB)
  rw [he,map_unitPlanarPoissonLaw_planarVagueWindowCountVector U (fun i ↦ measurable_const_smul _ (hB i))]

theorem map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) (B : I → Set ℂ)
    (hB : ∀ i,MeasurableSet (B i)) :
    (scaledBandSpectralPointProcessLaw μ s z : Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)=
      scaledBandWindowCountVectorLaw μ s z B := by
  let X (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) := (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  change (μ.map (PlanarVagueMeasure.ofFinite ∘ X)).map (planarVagueWindowCountVector B)=_
  rw [Measure.map_map (measurable_planarVagueWindowCountVector B hB)
    (PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX)]
  unfold scaledBandWindowCountVectorLaw
  congr 1
  funext A i
  change ⌊((PlanarVagueMeasure.ofFinite (X A)).measure (B i)).toReal⌋₊=_
  rw [measure_ofFinite_eq_windowCount _ (hB i),ENNReal.toReal_natCast,Nat.floor_natCast]
  rfl

theorem isBounded_smul_preimage_of_pos {r : ℝ} (hr : 0<r) {B : Set ℂ}
    (hB : Bornology.IsBounded B) : Bornology.IsBounded ((fun z : ℂ ↦ r • z) ⁻¹' B) := by
  obtain ⟨K,hK,hBK⟩ := hB.subset_ball_lt 0 (0:ℂ)
  refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0:ℂ) (K/r))).subset ?_
  intro z hz
  have h := mem_ball.mp (hBK hz)
  change dist (r • z) 0<K at h
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le] at h
  rw [mem_closedBall,dist_zero_right]
  exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h.le)

end NHBandPoisson
