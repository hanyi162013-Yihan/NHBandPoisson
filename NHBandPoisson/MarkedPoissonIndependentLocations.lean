module

public import NHBandPoisson.InfiniteProductColumns
public import NHBandPoisson.MarkedPoissonSpectralProjection
public import NHBandPoisson.ConditionedObservationLaw
public import NHBandPoisson.ProportionalPoissonConditionedPositions

/-! The full array of uniform marks is independent of the entire
unmarked Poisson state, including the active counts in every annulus. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace NHBandPoisson.MarkedPoissonAnnulus

open PlanarPoissonWindow (support positions rate)

def locationArrayLaw : Measure (ℕ→ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)

instance : IsProbabilityMeasure locationArrayLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)))

def separateLocations {m : ℕ} (p : State m) : PlanarPoissonWindow.State m×(ℕ→ℝ) :=
  (forgetLocation p,fun j ↦ (p.2 j).2)

theorem measurable_separateLocations (m : ℕ) : Measurable (separateLocations (m:=m)) :=
  (measurable_forgetLocation m).prodMk (Measurable.of_eval fun j ↦
    measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))

theorem map_law_separateLocations (m : ℕ) :
    (law m).map separateLocations=(PlanarPoissonWindow.law m).prod locationArrayLaw := by
  let κ := poissonMeasure (rate m)
  let ν := Measure.infinitePi (fun _ : ℕ ↦ positions m)
  let τ := locationArrayLaw
  let Q := Measure.infinitePi (fun _ : ℕ ↦ (positions m).prod uniformBlockLocationLaw)
  let e : ((ℕ→support m)×(ℕ→ℝ)) ≃ᵐ (ℕ→support m×ℝ) := pairColumnsEquiv
  let F : State m→ℕ×((ℕ→support m)×(ℕ→ℝ)) := Prod.map id e.symm
  let G : (ℕ×((ℕ→support m)×(ℕ→ℝ))) ≃ᵐ ((ℕ×(ℕ→support m))×(ℕ→ℝ)) :=
    MeasurableEquiv.prodAssoc.symm
  have hF : Measurable F := measurable_id.prodMap e.symm.measurable
  have hCol : Q.map e.symm=ν.prod τ :=
    map_infinitePi_prod_columns (fun _ : ℕ ↦ positions m) (fun _ : ℕ ↦ uniformBlockLocationLaw)
  change (κ.prod Q).map (G ∘ F)=(κ.prod ν).prod τ
  rw [← Measure.map_map G.measurable hF]
  unfold F
  rw [← Measure.map_prod_map _ _ measurable_id e.symm.measurable,Measure.map_id,hCol]
  exact (measurePreserving_prodAssoc κ ν τ).symm.map_eq

end NHBandPoisson.MarkedPoissonAnnulus

namespace NHBandPoisson.MarkedPoissonSample

def locationArray (x : State) (m j : ℕ) : ℝ := ((x m).2 j).2

def locationArrayLaw : Measure (ℕ→ℕ→ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ MarkedPoissonAnnulus.locationArrayLaw)

instance : IsProbabilityMeasure locationArrayLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ MarkedPoissonAnnulus.locationArrayLaw)))

theorem measurable_locationArray : Measurable locationArray :=
  Measurable.of_eval fun m ↦ (measurable_snd.comp (MarkedPoissonAnnulus.measurable_separateLocations m)).comp
    (measurable_pi_apply m)

theorem map_law_separateLocations :
    law.map (fun x ↦ (forgetLocations x,locationArray x))=
      PlanarPoissonSample.law.prod locationArrayLaw := by
  let F (x : State) (m : ℕ) := MarkedPoissonAnnulus.separateLocations (x m)
  let e : (PlanarPoissonSample.State×(ℕ→ℕ→ℝ)) ≃ᵐ
      ((m : ℕ)→PlanarPoissonWindow.State m×(ℕ→ℝ)) := pairColumnsEquiv
  have hF : Measurable F := Measurable.of_eval fun m ↦
    (MarkedPoissonAnnulus.measurable_separateLocations m).comp (measurable_pi_apply m)
  have hLaw : law.map F=
      Measure.infinitePi (fun m ↦ (PlanarPoissonWindow.law m).prod MarkedPoissonAnnulus.locationArrayLaw) := by
    change (Measure.infinitePi MarkedPoissonAnnulus.law).map F=_
    rw [show (Measure.infinitePi MarkedPoissonAnnulus.law).map F=
      Measure.infinitePi (fun m ↦ (MarkedPoissonAnnulus.law m).map MarkedPoissonAnnulus.separateLocations) from
        Measure.infinitePi_map_pi _ MarkedPoissonAnnulus.measurable_separateLocations]
    simp_rw [MarkedPoissonAnnulus.map_law_separateLocations]
  change law.map (e.symm ∘ F)=_
  rw [← Measure.map_map e.symm.measurable hF,hLaw]
  exact map_infinitePi_prod_columns PlanarPoissonWindow.law (fun _ : ℕ ↦ MarkedPoissonAnnulus.locationArrayLaw)

theorem map_cond_law_separateLocations {E : Set PlanarPoissonSample.State} (hE : MeasurableSet E) :
    (cond law (forgetLocations ⁻¹' E)).map (fun x ↦ (forgetLocations x,locationArray x))=
      (cond PlanarPoissonSample.law E).prod locationArrayLaw := by
  let F (x : State) := (forgetLocations x,locationArray x)
  have hF : MeasurePreserving F law (PlanarPoissonSample.law.prod locationArrayLaw) :=
    ⟨measurable_forgetLocations.prodMk measurable_locationArray,map_law_separateLocations⟩
  change (cond law (F ⁻¹' (Prod.fst ⁻¹' E))).map F=_
  rw [cond_map_of_measurePreserving hF (measurable_fst hE),cond_prod_preimage_fst]

end NHBandPoisson.MarkedPoissonSample
