module

public import NHBandPoisson.MarkedPoissonWholePlane

/-! Forgetting the uniform location of either orientation recovers
the original unit planar Poisson sample with its exact law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace NHBandPoisson

namespace MarkedPoissonAnnulus

open PlanarPoissonWindow (support rate positions)

def forgetLocation {m : ℕ} (p : State m) : PlanarPoissonWindow.State m :=
  (p.1,fun j ↦ (p.2 j).1)

theorem measurable_forgetLocation (m : ℕ) : Measurable (forgetLocation (m:=m)) :=
  measurable_fst.prodMk (Measurable.of_eval fun j ↦
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))

theorem map_law_forgetLocation (m : ℕ) :
    (law m).map forgetLocation=PlanarPoissonWindow.law m := by
  let ν := (positions m).prod uniformBlockLocationLaw
  let F (p : ℕ→support m×ℝ) (j : ℕ) := (p j).1
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  change ((ProbabilityTheory.poissonMeasure (rate m)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
    (Prod.map id F)=
    (ProbabilityTheory.poissonMeasure (rate m)).prod (Measure.infinitePi fun _ : ℕ ↦ positions m)
  rw [← Measure.map_prod_map _ _ measurable_id hF,Measure.map_id]
  rw [show (Measure.infinitePi fun _ : ℕ ↦ ν).map F=Measure.infinitePi (fun _ : ℕ ↦ ν.map Prod.fst) from
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_fst)]
  simp [ν,Measure.map_fst_prod]

theorem ae_mark_mem_unitInterval (m j : ℕ) :
    ∀ᵐ p ∂law m,(p.2 j).2∈Icc (0:ℝ) 1 := by
  let ν := (positions m).prod uniformBlockLocationLaw
  let M := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hM : M.map (fun q ↦ q j)=ν := Measure.infinitePi_map_eval _ j
  have hPair : ν.map Prod.snd=uniformBlockLocationLaw := by simp [ν,Measure.map_snd_prod]
  have hLaw : (law m).map Prod.snd=M := by
    change ((ProbabilityTheory.poissonMeasure (rate m)).prod M).map Prod.snd=M
    simp [Measure.map_snd_prod]
  have hU : ∀ᵐ t ∂uniformBlockLocationLaw,t∈Icc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hν : ∀ᵐ q ∂ν,q.2∈Icc (0:ℝ) 1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hPair.symm ▸ hU)
  have hActive : ∀ᵐ q ∂M,(q j).2∈Icc (0:ℝ) 1 :=
    ae_of_ae_map (measurable_pi_apply j).aemeasurable (hM.symm ▸ hν)
  exact ae_of_ae_map measurable_snd.aemeasurable (hLaw.symm ▸ hActive)

end MarkedPoissonAnnulus

namespace MarkedPoissonSample

def forgetLocations (x : State) : PlanarPoissonSample.State :=
  fun m ↦ MarkedPoissonAnnulus.forgetLocation (x m)

theorem measurable_forgetLocations : Measurable forgetLocations :=
  Measurable.of_eval fun m ↦ (MarkedPoissonAnnulus.measurable_forgetLocation m).comp (measurable_pi_apply m)

theorem map_law_forgetLocations : law.map forgetLocations=PlanarPoissonSample.law := by
  unfold law PlanarPoissonSample.law
  rw [show (Measure.infinitePi MarkedPoissonAnnulus.law).map forgetLocations=
    Measure.infinitePi (fun m ↦ (MarkedPoissonAnnulus.law m).map MarkedPoissonAnnulus.forgetLocation) from
    Measure.infinitePi_map_pi _ MarkedPoissonAnnulus.measurable_forgetLocation]
  simp_rw [MarkedPoissonAnnulus.map_law_forgetLocation]

theorem ae_marks_mem_unitInterval :
    ∀ᵐ x ∂law,∀ m j,((x m).2 j).2∈Icc (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro m
  rw [ae_all_iff]
  intro j
  have hEval : law.map (fun p ↦ p m)=MarkedPoissonAnnulus.law m := Measure.infinitePi_map_eval _ m
  exact ae_of_ae_map (measurable_pi_apply m).aemeasurable
    (hEval.symm ▸ MarkedPoissonAnnulus.ae_mark_mem_unitInterval m j)

end MarkedPoissonSample

end NHBandPoisson
