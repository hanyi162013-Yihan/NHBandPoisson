module

public import PeriodicBands.RealEntryLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual couplings of original real centered unit-variance entry laws -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

structure RealEntryCoupling (L R : RealEntryLaw) where
  joint : Measure (ℝ × ℝ)
  probability : IsProbabilityMeasure joint
  fst_map : Measure.map Prod.fst joint = L.law
  snd_map : Measure.map Prod.snd joint = R.law

attribute [instance] RealEntryCoupling.probability

theorem RealEntryCoupling.fst_measurePreserving {L R : RealEntryLaw} (C : RealEntryCoupling L R) :
    MeasurePreserving Prod.fst C.joint L.law := ⟨measurable_fst, C.fst_map⟩

theorem RealEntryCoupling.snd_measurePreserving {L R : RealEntryLaw} (C : RealEntryCoupling L R) :
    MeasurePreserving Prod.snd C.joint R.law := ⟨measurable_snd, C.snd_map⟩

theorem RealEntryCoupling.difference_square_integrable {L R : RealEntryLaw} (C : RealEntryCoupling L R) :
    Integrable (fun p : ℝ × ℝ => (p.2 - p.1) ^ 2) C.joint := by
  have h1 := C.fst_measurePreserving.integrable_comp_of_integrable L.square_integrable
  have h2 := C.snd_measurePreserving.integrable_comp_of_integrable R.square_integrable
  have hBound := (h1.const_mul 2).add (h2.const_mul 2)
  apply hBound.mono_nonneg (by fun_prop) (ae_of_all C.joint (fun p => sq_nonneg _))
  apply ae_of_all
  intro p
  change (p.2 - p.1) ^ 2 ≤ 2 * p.1 ^ 2 + 2 * p.2 ^ 2
  nlinarith [sq_nonneg (p.1 + p.2)]

def RealEntryCoupling.meanSquare {L R : RealEntryLaw} (C : RealEntryCoupling L R) : ℝ :=
  ∫ p, (p.2 - p.1) ^ 2 ∂C.joint

theorem RealEntryCoupling.meanSquare_nonneg {L R : RealEntryLaw} (C : RealEntryCoupling L R) :
    0 ≤ C.meanSquare := integral_nonneg (fun p => sq_nonneg _)

theorem RealEntryCoupling.meanSquare_le_four {L R : RealEntryLaw} (C : RealEntryCoupling L R) :
    C.meanSquare ≤ 4 := by
  have h1 := C.fst_measurePreserving.integrable_comp_of_integrable L.square_integrable
  have h2 := C.snd_measurePreserving.integrable_comp_of_integrable R.square_integrable
  change Integrable (fun p : ℝ × ℝ => p.1 ^ 2) C.joint at h1
  change Integrable (fun p : ℝ × ℝ => p.2 ^ 2) C.joint at h2
  have h := integral_mono C.difference_square_integrable ((h1.const_mul 2).add (h2.const_mul 2))
    (fun p => by change (p.2 - p.1) ^ 2 ≤ 2 * p.1 ^ 2 + 2 * p.2 ^ 2; nlinarith [sq_nonneg (p.1 + p.2)])
  change C.meanSquare ≤ ∫ p, 2 * p.1 ^ 2 + 2 * p.2 ^ 2 ∂C.joint at h
  rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul] at h
  have hF := EllipticLaw.integral_comp_measurePreserving C.fst_measurePreserving
    (g := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
  have hS := EllipticLaw.integral_comp_measurePreserving C.snd_measurePreserving
    (g := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
  have hF' : (∫ p : ℝ × ℝ, p.1 ^ 2 ∂C.joint) = 1 := hF.trans L.variance
  have hS' : (∫ p : ℝ × ℝ, p.2 ^ 2 ∂C.joint) = 1 := hS.trans R.variance
  rw [hF', hS'] at h
  norm_num at h ⊢
  exact h

def independentRealEntryCoupling (L R : RealEntryLaw) : RealEntryCoupling L R where
  joint := L.law.prod R.law
  probability := inferInstance
  fst_map := (measurePreserving_fst : MeasurePreserving Prod.fst (L.law.prod R.law) L.law).map_eq
  snd_map := (measurePreserving_snd : MeasurePreserving Prod.snd (L.law.prod R.law) R.law).map_eq

end PeriodicBands
