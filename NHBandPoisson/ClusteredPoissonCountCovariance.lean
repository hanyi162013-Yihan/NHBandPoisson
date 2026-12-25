module

public import NHBandPoisson.ClusteredPoissonCountVectorLaw
public import NHBandPoisson.PlanarPoissonOverlapCovariance

/-! The limiting covariance is the area of the anchor-relative overlap
inside a cluster and is zero between distinct clusters. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace NHBandPoisson

theorem covariance_ringOpenClusteredPoissonSpectralGeometry_counts {C J : Type*}
    (d : C → J → ℂ) {B : C × J → ℕ → Set ℂ}
    (hB : ∀ j m, MeasurableSet (B j m)) (hBb : ∀ j m, Bornology.IsBounded (B j m))
    (p q : ClusteredSpectralView C J × ℕ) :
    let U (j : ClusteredSpectralView C J × ℕ) :=
      translatedWindow (d j.1.2.1 j.1.2.2) (B j.1.2 j.2)
    cov[(fun g : RingOpenClusteredSpectralGeometry C J ↦ (g.2 p : ℝ)),
        (fun g : RingOpenClusteredSpectralGeometry C J ↦ (g.2 q : ℝ));
        (independentPlanarPoissonSampleLaw C).map (ringOpenClusteredPoissonSpectralGeometry d B)] =
      if p.1.2.1 = q.1.2.1 then volume.real (U p ∩ U q) else 0 := by
  classical
  intro U
  let c := p.1.2.1
  let c' := q.1.2.1
  let Q := independentPlanarPoissonSampleLaw C
  let Z := ringOpenClusteredPoissonSpectralGeometry d B
  let X (j : ClusteredSpectralView C J × ℕ) (x : PlanarPoissonSample.State) :=
    (PlanarPoissonSample.borelWindowCount (U j) x : ℝ)
  have hU j : MeasurableSet (U j) := measurableSet_translatedWindow _ (hB _ _)
  have hUb j : Bornology.IsBounded (U j) := isBounded_translatedWindow _ (hBb _ _)
  have hCast : Measurable (fun m : ℕ ↦ (m : ℝ)) := Measurable.of_discrete
  have hX j : Measurable (X j) := hCast.comp (PlanarPoissonSample.measurable_borelWindowCount (hU j))
  have hF (j : ClusteredSpectralView C J × ℕ) :
      Measurable (fun g : RingOpenClusteredSpectralGeometry C J ↦ (g.2 j : ℝ)) :=
    hCast.comp ((measurable_pi_apply j).comp measurable_snd)
  rw [covariance_map_fun (hF p).aestronglyMeasurable (hF q).aestronglyMeasurable
    (measurable_ringOpenClusteredPoissonSpectralGeometry d hB).aemeasurable]
  change cov[(fun x ↦ X p (x c)), (fun x ↦ X q (x c')); Q] =
    if c = c' then volume.real (U p ∩ U q) else 0
  by_cases he : c = c'
  · rw [if_pos he, ← he, ← covariance_map_fun (hX p).aestronglyMeasurable (hX q).aestronglyMeasurable
      (measurable_pi_apply c).aemeasurable, map_independentPlanarPoissonSampleLaw_eval c]
    exact PlanarPoissonSample.covariance_borelWindowCount (hU p) (hU q) (hUb p) (hUb q)
  · rw [if_neg he]
    have hInd : iIndepFun (fun j (x : C → PlanarPoissonSample.State) ↦ x j) Q :=
      iIndepFun_infinitePi (X := fun _ (x : PlanarPoissonSample.State) ↦ x) (fun _ ↦ measurable_id)
    have hLp (j : ClusteredSpectralView C J × ℕ) (b : C) : MemLp (fun x ↦ X j (x b)) 2 Q := by
      have h := PlanarPoissonSample.memLp_borelWindowCount (hU j) (hUb j)
      rw [← map_independentPlanarPoissonSampleLaw_eval b] at h
      exact h.comp_of_map (measurable_pi_apply b).aemeasurable
    exact ((hInd.indepFun he).comp (hX p) (hX q)).covariance_eq_zero (hLp p c) (hLp q c')

end NHBandPoisson
