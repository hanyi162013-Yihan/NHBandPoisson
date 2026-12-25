module

public import NHBandPoisson.PeriodicSampledAnchorRecentering
public import NHBandPoisson.LocallyFiniteVagueMovingMap
public import Mathlib.Topology.Algebra.ConstMulAction

/-! An affine change of the unfolded spectral coordinate transports
the same sampled anchors and centered profiles. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function TopologicalSpace
open scoped Topology Matrix ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev SampledAnchorAffineParameters := {r : ℝ // 0 < r} × ℂ

def sampledAnchorSpectralAffine (p : SampledAnchorAffineParameters × SampledAnchorProfilePoint) :
    SampledAnchorProfilePoint :=
  let (d, x) := p
  (x.1, (((d.1.val : ℂ) * (x.2.1.1 - d.2), x.2.1.2), x.2.2))

def sampledAnchorSpectralAffineUndo (p : SampledAnchorAffineParameters × SampledAnchorProfilePoint) :
    SampledAnchorProfilePoint :=
  let (d, x) := p
  (x.1, ((x.2.1.1 / (d.1.val : ℂ) + d.2, x.2.1.2), x.2.2))

theorem continuous_sampledAnchorSpectralAffine : Continuous sampledAnchorSpectralAffine := by
  have hScale : Continuous (fun p : SampledAnchorAffineParameters × SampledAnchorProfilePoint ↦ (p.1.1.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hDiff : Continuous (fun p : SampledAnchorAffineParameters × SampledAnchorProfilePoint ↦ p.2.2.1.1 - p.1.2) :=
    (continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
      (continuous_snd.comp continuous_fst)
  exact (continuous_fst.comp continuous_snd).prodMk
    (((hScale.mul hDiff).prodMk (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))

theorem continuous_sampledAnchorSpectralAffineUndo : Continuous sampledAnchorSpectralAffineUndo := by
  have hScale : Continuous (fun p : SampledAnchorAffineParameters × SampledAnchorProfilePoint ↦ (p.1.1.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hScaleNe (p : SampledAnchorAffineParameters × SampledAnchorProfilePoint) : (p.1.1.val : ℂ) ≠ 0 := by
    exact_mod_cast p.1.1.property.ne'
  have hPoint : Continuous (fun p : SampledAnchorAffineParameters × SampledAnchorProfilePoint ↦ p.2.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hSum := (hPoint.div hScale hScaleNe).add (continuous_snd.comp continuous_fst)
  exact (continuous_fst.comp continuous_snd).prodMk
    ((hSum.prodMk (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))

theorem sampledAnchorSpectralAffineUndo_leftInverse (d : SampledAnchorAffineParameters) (x : SampledAnchorProfilePoint) :
    sampledAnchorSpectralAffineUndo (d, sampledAnchorSpectralAffine (d, x)) = x := by
  have hScale : (d.1.val : ℂ) ≠ 0 := by exact_mod_cast d.1.property.ne'
  simp only [sampledAnchorSpectralAffine, sampledAnchorSpectralAffineUndo, mul_comm (d.1.val : ℂ),
    mul_div_cancel_right₀ _ hScale, sub_add_cancel]

theorem isProperMap_sampledAnchorSpectralAffine (d : SampledAnchorAffineParameters) :
    IsProperMap (fun x ↦ sampledAnchorSpectralAffine (d, x)) := by
  have hScale : (d.1.val : ℂ) ≠ 0 := by exact_mod_cast d.1.property.ne'
  let e := (Homeomorph.subRight d.2).trans (Homeomorph.smulOfNeZero (α := ℂ) (d.1.val : ℂ) hScale)
  exact isProperMap_id.prodMap ((e.isProperMap.prodMap isProperMap_id).prodMap isProperMap_id)

def affineSampledAnchorProfileObservation (d : SampledAnchorAffineParameters) :
    SampledAnchorProfileObservation → SampledAnchorProfileObservation :=
  mapProper (isProperMap_sampledAnchorSpectralAffine d)

theorem affineSampledAnchorProfileObservation_one (a : ℂ) (p : SampledAnchorProfileObservation) :
    affineSampledAnchorProfileObservation (⟨1, zero_lt_one⟩, a) p = translateSampledAnchorProfileObservation a p := by
  apply ext_measure
  change p.measure.map (fun x ↦ sampledAnchorSpectralAffine ((⟨1, zero_lt_one⟩, a), x)) =
    p.measure.map (sampledAnchorSpectralTranslation a)
  congr 1
  funext x
  simp [sampledAnchorSpectralAffine, sampledAnchorSpectralTranslation]

theorem tendsto_affineSampledAnchorProfileObservation
    {d : SampledAnchorAffineParameters} {r : ℕ → SampledAnchorAffineParameters} (hR : Tendsto r atTop (𝓝 d))
    {p : ℕ → SampledAnchorProfileObservation} {q : SampledAnchorProfileObservation}
    (hP : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n ↦ affineSampledAnchorProfileObservation (r n) (p n)) atTop
      (𝓝 (affineSampledAnchorProfileObservation d q)) := by
  let : MetricSpace SampledAnchorProfilePoint := metrizableSpaceMetric SampledAnchorProfilePoint
  exact tendsto_mapProper_family sampledAnchorSpectralAffine sampledAnchorSpectralAffineUndo
    continuous_sampledAnchorSpectralAffine continuous_sampledAnchorSpectralAffineUndo
    sampledAnchorSpectralAffineUndo_leftInverse isProperMap_sampledAnchorSpectralAffine hR hP

theorem periodicSampledAnchorProfileObservation_rescale_recenter {W L : ℕ} [NeZero L]
    (s : ℝ) (hs : s ≠ 0) (z : ℂ) (p : FullAnchorInput W L) (d : SampledAnchorAffineParameters) :
    periodicSampledAnchorProfileObservation (d.1.val * s) (z + d.2 / (s : ℂ)) p =
      affineSampledAnchorProfileObservation d (periodicSampledAnchorProfileObservation s z p) := by
  rw [periodicSampledAnchorProfileObservation_eq_labeled, periodicSampledAnchorProfileObservation_eq_labeled]
  unfold affineSampledAnchorProfileObservation
  rw [mapProper_finite_ofAtoms]
  congr 2
  funext ⟨b, j⟩
  have h (w : ℂ) : ((d.1.val * s : ℝ) : ℂ) * (w - (z + d.2 / (s : ℂ))) =
      (d.1.val : ℂ) * ((s : ℂ) * (w - z) - d.2) := by
    rw [Complex.ofReal_mul, mul_assoc, complex_mul_sub_recentered s hs]
  cases b
  · change (false, (((((d.1.val * s : ℝ) : ℂ) * (orderedEigenvalues p.1 j - (z + d.2 / (s : ℂ)))), _), _)) =
      (false, (((d.1.val : ℂ) * ((s : ℂ) * (orderedEigenvalues p.1 j - z) - d.2), _), _))
    rw [h]
    rfl
  · change (true, (((((d.1.val * s : ℝ) : ℂ) * (conj (orderedEigenvalues p.1ᴴ j) - (z + d.2 / (s : ℂ)))), _), _)) =
      (true, (((d.1.val : ℂ) * ((s : ℂ) * (conj (orderedEigenvalues p.1ᴴ j) - z) - d.2), _), _))
    rw [h]
    rfl

end NHBandPoisson
