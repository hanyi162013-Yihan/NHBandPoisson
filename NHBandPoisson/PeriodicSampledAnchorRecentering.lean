module

public import NHBandPoisson.PeriodicSampledAnchorVagueLaw
public import NHBandPoisson.LocallyFiniteVagueProperMap
public import NHBandPoisson.SeparatedNaturalUnfoldingLimit
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! Moving the spectral center translates the sampled-anchor point
measure, keeping every sampled block and its centered profile. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology Matrix ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {W L : ℕ} [NeZero L]

def labeledSampledAnchorProfilePoint (s : ℝ) (z : ℂ) (p : FullAnchorInput W L)
    (i : OrientedLineLabels W L) : SampledAnchorProfilePoint :=
  let a := p.2 i
  (i.1, ((periodicLocationPoints false i.1 s z p.1 i.2).1, blockCoordinate a),
    wrapBlockProfileMark (periodicProfileMark i.1 (rotateRingBlocks a p.1) i.2))

theorem fullSampledRankObservation_eq_labeledPoint (b : Bool) (s : ℝ) (z : ℂ) (p : FullAnchorInput W L)
    (r : Fin (Fintype.card (Site W L))) :
    (b, fullSampledRankObservation b s z r p) =
      labeledSampledAnchorProfilePoint s z p (b, periodicRadialRankLineIndex b s z r p.1) := by
  simp only [fullSampledRankObservation, readFullRankAnchor, periodicNearestMarkedPoint_eq_radialRankLineIndex,
    centerAtRingAnchor, periodicSelectedCircleProfileMark, periodicRadialRankLineIndex_rotateRingBlocks,
    labeledSampledAnchorProfilePoint]

theorem periodicSampledAnchorProfileObservation_eq_labeled (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    periodicSampledAnchorProfileObservation s z p =
      finite (FiniteBorelObservation.ofAtoms Finset.univ (labeledSampledAnchorProfilePoint s z p)) := by
  apply ext_measure
  change (∑ i : OrientedLineLabels W L, Measure.dirac (i.1, fullSampledRankObservation i.1 s z i.2 p)) =
    ∑ i : OrientedLineLabels W L, Measure.dirac (labeledSampledAnchorProfilePoint s z p i)
  simp_rw [Fintype.sum_prod_type, fullSampledRankObservation_eq_labeledPoint]
  apply Finset.sum_congr rfl
  intro b _
  let e := Equiv.ofBijective _ (bijective_periodicRadialRankLineIndex b s z p.1)
  exact e.sum_comp (fun j ↦ Measure.dirac (labeledSampledAnchorProfilePoint s z p (b, j)))

def sampledAnchorSpectralTranslation (a : ℂ) (p : SampledAnchorProfilePoint) : SampledAnchorProfilePoint :=
  (p.1, ((p.2.1.1 - a, p.2.1.2), p.2.2))

theorem isProperMap_sampledAnchorSpectralTranslation (a : ℂ) : IsProperMap (sampledAnchorSpectralTranslation a) :=
  isProperMap_id.prodMap (((Homeomorph.subRight a).isProperMap.prodMap isProperMap_id).prodMap isProperMap_id)

def translateSampledAnchorProfileObservation (a : ℂ) : SampledAnchorProfileObservation → SampledAnchorProfileObservation :=
  mapProper (isProperMap_sampledAnchorSpectralTranslation a)

theorem continuous_translateSampledAnchorProfileObservation (a : ℂ) :
    Continuous (translateSampledAnchorProfileObservation a) :=
  continuous_mapProper (isProperMap_sampledAnchorSpectralTranslation a)

theorem periodicSampledAnchorProfileObservation_recenter (s : ℝ) (hs : s ≠ 0) (z a : ℂ) (p : FullAnchorInput W L) :
    periodicSampledAnchorProfileObservation s (z + a / (s : ℂ)) p =
      translateSampledAnchorProfileObservation a (periodicSampledAnchorProfileObservation s z p) := by
  rw [periodicSampledAnchorProfileObservation_eq_labeled, periodicSampledAnchorProfileObservation_eq_labeled]
  unfold translateSampledAnchorProfileObservation
  rw [mapProper_finite_ofAtoms]
  congr 2
  funext ⟨b, j⟩
  cases b
  · change (false, ((((s : ℂ) * (orderedEigenvalues p.1 j - (z + a / (s : ℂ)))), _), _)) =
      (false, ((((s : ℂ) * (orderedEigenvalues p.1 j - z) - a), _), _))
    rw [complex_mul_sub_recentered s hs]
    rfl
  · change (true, ((((s : ℂ) * (conj (orderedEigenvalues p.1ᴴ j) - (z + a / (s : ℂ)))), _), _)) =
      (true, ((((s : ℂ) * (conj (orderedEigenvalues p.1ᴴ j) - z) - a), _), _))
    rw [complex_mul_sub_recentered s hs]
    rfl

end NHBandPoisson
