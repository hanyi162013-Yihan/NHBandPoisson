module

public import NHBandPoisson.DirectedSegmentSwitchObservation
public import NHBandPoisson.PoissonOrientedRadialLaw
public import NHBandPoisson.FiniteObservationPushforward

/-! The marks expressed as displacements from each switch center
have a law independent of the location and orientation of the line. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

theorem directedSegmentSwitchMarks_comp_equiv {I J : Type*} (x y : I → ℂ) (r : ℝ) (e : J ≃ I) :
    directedSegmentSwitchMarks (x ∘ e) (y ∘ e) r = directedSegmentSwitchMarks x y r := by
  ext p
  constructor
  · rintro ⟨i,j,hRe,hT,hMin,hEq,hMark⟩
    refine ⟨e i,e j,hRe,hT,fun k ↦ ?_,hEq,hMark⟩
    obtain ⟨l,rfl⟩ := e.surjective k
    exact hMin l
  · rintro ⟨i,j,hRe,hT,hMin,hEq,hMark⟩
    obtain ⟨l,rfl⟩ := e.surjective i
    obtain ⟨k,rfl⟩ := e.surjective j
    exact ⟨l,k,hRe,hT,fun q ↦ hMin (e q),hEq,hMark⟩

theorem directedSegmentSwitchObservation_comp_equiv {I J : Type*} (x y : I → ℂ) (r : ℝ) (e : J ≃ I) :
    directedSegmentSwitchObservation (x ∘ e) (y ∘ e) r = directedSegmentSwitchObservation x y r := by
  simp only [directedSegmentSwitchObservation,directedSegmentSwitchMarks_comp_equiv]

def centeredSegmentSwitchMark (p : SegmentSwitchMark) : SegmentSwitchMark :=
  (p.1,p.2.1-(p.1:ℂ),p.2.2-(p.1:ℂ))

theorem continuous_centeredSegmentSwitchMark : Continuous centeredSegmentSwitchMark := by
  unfold centeredSegmentSwitchMark
  fun_prop

def centeredSegmentSwitchObservation {I : Type*} (x : I → ℂ) (r : ℝ) :
    FiniteBorelObservation SegmentSwitchMark :=
  FiniteBorelObservation.pushforward centeredSegmentSwitchMark (directedSegmentSwitchObservation x x r)

theorem measurable_centeredSegmentSwitchObservation {Ω I : Type*} [MeasurableSpace Ω] [Encodable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) :
    Measurable (fun p ↦ centeredSegmentSwitchObservation (X p) r) :=
  (FiniteBorelObservation.measurable_pushforward continuous_centeredSegmentSwitchMark.measurable).comp
    (measurable_directedSegmentSwitchObservation hX hX r)

namespace PlanarPoissonSample

def poissonAffineCenteredSwitchObservation (a u : ℂ) (r : ℝ) (p : State) :
    FiniteBorelObservation SegmentSwitchMark :=
  centeredSegmentSwitchObservation (orientedRadialSpectralPoint a u p) r

theorem measurable_poissonAffineCenteredSwitchObservation (a u : ℂ) (r : ℝ) :
    Measurable (poissonAffineCenteredSwitchObservation a u r) :=
  measurable_centeredSegmentSwitchObservation
    (fun j ↦ (measurable_pi_apply j).comp (measurable_orientedRadialSpectralPoint a u)) r

theorem map_law_poissonAffineCenteredSwitchObservation (a u : ℂ) (hu : ‖u‖ = 1) (r : ℝ) :
    law.map (poissonAffineCenteredSwitchObservation a u r) =
      law.map (fun p ↦ centeredSegmentSwitchObservation (radialSpectralPoint p) r) := by
  let F (x : ℕ → ℂ) := centeredSegmentSwitchObservation x r
  have hF : Measurable F := measurable_centeredSegmentSwitchObservation measurable_pi_apply r
  change law.map (F ∘ orientedRadialSpectralPoint a u) = law.map (F ∘ radialSpectralPoint)
  rw [← Measure.map_map hF (measurable_orientedRadialSpectralPoint a u),
    ← Measure.map_map hF (measurable_pi_iff.mpr measurable_radialSpectralPoint),
    map_law_orientedRadialSpectralPoint a u hu]

theorem ae_poissonAffineCenteredSwitchObservation_eq (a u : ℂ) (r : ℝ) :
    ∀ᵐ p ∂law, poissonAffineCenteredSwitchObservation a u r p =
      centeredSegmentSwitchObservation (fun j ↦ u⁻¹*(radialSpectralPoint p j-a)) r := by
  filter_upwards [ae_exists_equiv_translatedRadialSpectralPoint a] with p ⟨e,he⟩
  let X (j : ℕ) := u⁻¹*(radialSpectralPoint p j-a)
  have h : orientedRadialSpectralPoint a u p = X ∘ e := by
    funext j
    change u⁻¹*(translatedRadialSpectralPoint a p j) = _
    rw [he]
    rfl
  change centeredSegmentSwitchObservation (orientedRadialSpectralPoint a u p) r = _
  rw [h]
  simp only [centeredSegmentSwitchObservation,directedSegmentSwitchObservation_comp_equiv]
  rfl

end PlanarPoissonSample

end NHBandPoisson
