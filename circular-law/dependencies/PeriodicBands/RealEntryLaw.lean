module

public import PeriodicBands.AtomicExample
public import EllipticLaw.Section4.SecondMoment
public import EllipticLaw.Section4.DiniAtomless

/-! # Real centered variance-one laws without density or Dini assumptions -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

structure RealEntryLaw where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  memLp : MemLp (fun x : ℝ => x) 2 law
  centered : (∫ x, x ∂law) = 0
  variance : (∫ x, x ^ 2 ∂law) = 1

attribute [instance] RealEntryLaw.probability

theorem RealEntryLaw.integrable (L : RealEntryLaw) : Integrable (fun x : ℝ => x) L.law :=
  L.memLp.integrable (by norm_num)

theorem RealEntryLaw.square_integrable (L : RealEntryLaw) :
    Integrable (fun x : ℝ => x ^ 2) L.law := by
  have h := (memLp_two_iff_integrable_sq_norm L.memLp.aestronglyMeasurable).mp L.memLp
  simpa only [Real.norm_eq_abs, sq_abs] using h

def sparseRademacherEntryLaw : RealEntryLaw where
  law := sparseRademacherLaw
  probability := inferInstance
  memLp := by
    apply (memLp_two_iff_integrable_sq_norm (sparseRademacherLaw_integrable (fun x => x)).aestronglyMeasurable).mpr
    exact sparseRademacherLaw_integrable _
  centered := sparseRademacherLaw_centered
  variance := sparseRademacherLaw_variance

def RealEntryLaw.complexLaw (L : RealEntryLaw) : Measure ℂ := Measure.map Complex.ofReal L.law

instance RealEntryLaw.complexLaw_probability (L : RealEntryLaw) : IsProbabilityMeasure L.complexLaw := by
  unfold RealEntryLaw.complexLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem RealEntryLaw.complex_integrable (L : RealEntryLaw) :
    Integrable (fun z : ℂ => z) L.complexLaw := by
  rw [RealEntryLaw.complexLaw]
  apply (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
  exact L.integrable.ofReal

def RealEntryLaw.toCenteredUnitLaw (L : RealEntryLaw) : EllipticLaw.Section4.CenteredUnitLaw where
  law := L.complexLaw
  probability := inferInstance
  memLp := by
    rw [RealEntryLaw.complexLaw]
    apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    simpa only [Function.comp_def, id_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] using L.square_integrable
  centered := by
    change (∫ z, id z ∂Measure.map Complex.ofReal L.law) = 0
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    change (∫ x : ℝ, (x : ℂ) ∂L.law) = 0
    rw [integral_complex_ofReal, L.centered, Complex.ofReal_zero]
  variance := by
    rw [RealEntryLaw.complexLaw, integral_map (by fun_prop) (by fun_prop)]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using L.variance

theorem RealEntryLaw.secondMoment_eq_permanent (L : RealEntryLaw)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : EllipticLaw.Section4.PermutationPhases ι) (S : EllipticLaw.Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ) :
    (∫ x, ‖EllipticLaw.Section4.randomPolynomialValue w S a z x‖ ^ 2
      ∂EllipticLaw.Section4.sampleMeasure L.toCenteredUnitLaw ι) =
      Matrix.permanent (EllipticLaw.Section4.activityMatrix S (EllipticLaw.Section4.diagonalActivity a z)) :=
  EllipticLaw.Section4.secondMoment_eq_permanent L.toCenteredUnitLaw w S hS a z

theorem RealEntryLaw.complexLaw_atom (L : RealEntryLaw) (x : ℝ) :
    L.complexLaw {(x : ℂ)} = L.law {x} := by
  rw [RealEntryLaw.complexLaw, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext y
  simp

theorem sparseRademacher_complex_not_dini :
    ¬ EllipticLaw.Section4.HasDiniSmallBall sparseRademacherEntryLaw.complexLaw := by
  intro hD
  letI := EllipticLaw.Section4.dini_noAtoms sparseRademacherEntryLaw.complexLaw hD
  have h0 := measure_singleton (μ := sparseRademacherEntryLaw.complexLaw) ((0 : ℝ) : ℂ)
  rw [RealEntryLaw.complexLaw_atom] at h0
  change sparseRademacherLaw {0} = 0 at h0
  rw [sparseRademacherLaw_atom_zero] at h0
  norm_num at h0

end PeriodicBands
