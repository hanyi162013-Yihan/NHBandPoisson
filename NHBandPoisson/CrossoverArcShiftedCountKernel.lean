module

public import NHBandPoisson.CrossoverArcDiskShiftIntensity
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Conditional laws of arc-pencil count vectors after independent disk shifts. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ} {I J : Type*} [Fintype J]

def crossoverArcShiftedWindowCount (A : Finset (Fin L)) (a : Fin L → ℂ) (ε : ℂ)
    (D : Set ℂ) (p : BandMatrix W L × ℂ) : ℕ :=
  crossoverArcWindowEquationCount A (crossoverArcAddGaussianShift A (ε*p.2,p.1)) a ε D

theorem measurable_crossoverArcShiftedWindowCount (A : Finset (Fin L)) (a : Fin L → ℂ)
    (ε : ℂ) {D : Set ℂ} (hD : IsCompact D) :
    Measurable (crossoverArcShiftedWindowCount (W:=W) A a ε D) :=
  (measurable_crossoverArcWindowEquationCount A a ε hD).comp
    ((continuous_crossoverArcAddGaussianShift A).measurable.comp
      (((continuous_const.mul continuous_snd).measurable).prodMk measurable_fst))

def crossoverArcShiftedCountKernel (A : Finset (Fin L)) (a : Fin L → ℂ)
    (ε : ℂ) (m : ℝ) {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) :
    Kernel (BandMatrix W L) (I → ℕ) where
  toFun X := (crossoverArcUniformDiskShift m).map (fun t i ↦ crossoverArcShiftedWindowCount A a ε (D i) (X,t))
  measurable' := by
    have : IsFiniteMeasure (crossoverArcUniformDiskShift m) := by
      constructor
      rw [crossoverArcUniformDiskShift, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0:ℂ) m).measure_lt_top
    let F (p : BandMatrix W L × ℂ) (i : I) := crossoverArcShiftedWindowCount A a ε (D i) p
    have hF : Measurable F := Measurable.of_eval fun i ↦
      measurable_crossoverArcShiftedWindowCount A a ε (hD i)
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have hFS := hF hS
    have hF₀ (X : BandMatrix W L) : Measurable (fun t ↦ F (X,t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    change Measurable (fun X : BandMatrix W L ↦
      ((crossoverArcUniformDiskShift m).map (fun t ↦ F (X,t))) S)
    simp_rw [Measure.map_apply (hF₀ _) hS]
    have hI : Measurable ((F ⁻¹' S).indicator (1 : BandMatrix W L × ℂ → ℝ≥0∞)) :=
      measurable_const.indicator hFS
    convert hI.lintegral_prod_right' (ν:=crossoverArcUniformDiskShift m) using 1
    funext X
    rw [← lintegral_indicator_one (hF₀ X hS)]
    apply lintegral_congr
    intro t
    rfl

theorem isMarkovKernel_crossoverArcShiftedCountKernel (A : Finset (Fin L))
    (a : Fin L → ℂ) (ε : ℂ) {m : ℝ} (hm : 0<m)
    {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) :
    IsMarkovKernel (crossoverArcShiftedCountKernel (W:=W) A a ε m hD) := by
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift m) := isProbabilityMeasure_crossoverArcUniformDiskShift hm
  constructor
  intro X
  have hF : Measurable (fun t i ↦ crossoverArcShiftedWindowCount (W:=W) A a ε (D i) (X,t)) :=
    Measurable.of_eval fun i ↦ (measurable_crossoverArcShiftedWindowCount A a ε (hD i)).comp
      (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance

theorem map_crossoverArcShiftedCountVectors_independent_diskShifts
    (A : J→Finset (Fin L)) (X : BandMatrix W L) (a : J → Fin L → ℂ) (ε : ℂ)
    {m : ℝ} (hm : 0<m) {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) :
    (Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift m)).map
      (fun t j i ↦ crossoverArcShiftedWindowCount (A j) (a j) ε (D i) (X,t j)) =
      Measure.pi (fun j ↦ crossoverArcShiftedCountKernel (A j) (a j) ε m hD X) := by
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift m) := isProbabilityMeasure_crossoverArcUniformDiskShift hm
  have hF j : Measurable (fun t i ↦ crossoverArcShiftedWindowCount (A j) (a j) ε (D i) (X,t)) :=
    Measurable.of_eval fun i ↦ (measurable_crossoverArcShiftedWindowCount _ _ _ (hD i)).comp
      (measurable_const.prodMk measurable_id)
  exact Measure.pi_map_pi (fun j ↦ (hF j).aemeasurable)

theorem ae_integral_crossoverArcShiftedWindowCount_eq_intensity (hW : 0<W)
    (A : Finset (Fin L)) (a : Fin L → ℂ) {ε : ℂ} (hε : ε≠0) {m d : ℝ} (hm : 0<m) (hd : 0<d)
    {D : Set ℂ} (hD : IsCompact D) :
    ∀ᵐ X ∂matrixLaw W L,
      (∫ t,(crossoverArcShiftedWindowCount A a ε D (X,t):ℝ) ∂crossoverArcUniformDiskShift m) =
        ∫ u in D,crossoverRingArcDiskShiftIntensity A a ε m d (X,u) := by
  filter_upwards [ae_crossoverRingArcPencilPolynomial_separable hW A a hε,
    ae_crossoverRingArcDiskShiftIntensity_eq_density hW A a hε hm hd] with X hSep hDensity
  have hM : Measurable (fun t ↦ crossoverArcShiftedWindowCount A a ε D (X,t)) :=
    (measurable_crossoverArcShiftedWindowCount A a ε hD).comp (measurable_const.prodMk measurable_id)
  have hMReal := (Measurable.of_discrete : Measurable (Nat.cast : ℕ→ℝ)).comp hM
  have hF : Measurable (fun u ↦ crossoverRingArcDiskShiftIntensity A a ε m d (X,u)) :=
    (measurable_crossoverRingArcDiskShiftIntensity _ _ _ _ _).comp (measurable_const.prodMk measurable_id)
  have hL := lintegral_crossoverArcWindowEquationCount_diskShift A X a hε hSep.ne_zero m hD.measurableSet
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) hMReal.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦
      (crossoverRingArcDiskShiftIntensity_bounds A a ε hm hd (X,u)).1) hF.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  change (∫⁻ t,(crossoverArcWindowEquationCount A
    (crossoverArcAddGaussianShift A (ε*t,X)) a ε D:ℝ≥0∞) ∂crossoverArcUniformDiskShift m).toReal=_
  rw [hL]
  congr 1
  apply lintegral_congr
  intro u
  rw [hDensity,ENNReal.ofReal_toReal]
  rw [crossoverArcShiftedFiniteRootDensity_eq_diskCount]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)

end NHBandPoisson
