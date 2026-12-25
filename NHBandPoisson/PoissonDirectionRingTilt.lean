module

public import NHBandPoisson.PoissonDirectionRingDrop
public import NHBandPoisson.GrowingDensityPinConditionalGibbs

/-! Conditioning on a missing share u lowers exactly one vertex coefficient.
The corresponding tilted Gibbs measure agrees with the variable-coefficient
law up to a scalar independent of the increments. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


def tilt (r : Fin ℓ) (q : ℝ) (y : RingIncrements ℓ) := 3*q / ratio y.val r

def coeff (r : Fin ℓ) (q u : ℝ) (i : Fin ℓ) := if i = r then q*(1-u) else q

theorem coeff_bound (r j : Fin ℓ) {q δ u : ℝ} (hq : q ∈ Icc 0 (1-δ)) (hu : u ∈ Icc 0 1) :
    coeff r q u j ∈ Icc 0 (1-δ) := by
  unfold coeff
  split
  · exact ⟨mul_nonneg hq.1 (sub_nonneg.mpr hu.2),
      (mul_le_of_le_one_right hq.1 (sub_le_self _ hu.1)).trans hq.2⟩
  · exact hq

theorem tilt_mem (r : Fin ℓ) {q : ℝ} (hq : 0 ≤ q) (y : RingIncrements ℓ) :
    tilt r q y ∈ Icc 0 (3*q) := by
  have he : 1 ≤ ratio y.val r := one_le_neighborhoodRatio _ _
  exact ⟨div_nonneg (by positivity) (zero_le_one.trans he),
    div_le_self (by positivity) he⟩

theorem measurable_tilt (r : Fin ℓ) (q : ℝ) : Measurable (tilt r q) := by
  have h : Measurable (fun y : RingIncrements ℓ ↦ y.val) := measurable_subtype_coe
  unfold tilt ratio neighborhoodRatio
  have hv (i : Fin ℓ) := (measurable_pi_apply i).comp h
  exact measurable_const.div ((measurable_const.add
    (Real.continuous_exp.measurable.comp (hv _).neg)).add
    (Real.continuous_exp.measurable.comp (hv _)))

theorem tilt_margin (r : Fin ℓ) (q u : ℝ) (y : RingIncrements ℓ) :
    margin (coeff r q u) y.val r = 1 - (1-u)*tilt r q y := by
  simp only [margin,coeff,ite_true,tilt]
  ring

theorem tilt_energy (r : Fin ℓ) (q u : ℝ) (y : RingIncrements ℓ) :
    periodicEnergy (coeff r q u) y.val =
      periodicEnergy (fun _ ↦ q) y.val + u*q-u*tilt r q y := by
  have h (i : Fin ℓ) :
      localEnergy (coeff r q u i) (y.val ((finRotate ℓ).symm i)) (y.val i) =
        localEnergy q (y.val ((finRotate ℓ).symm i)) (y.val i) +
          (if i = r then u*q-u*tilt r q y else 0) := by
    by_cases he : i = r
    · subst i
      simp only [localEnergy,ratioEnergy,coeff,ite_true,tilt,ratio]
      ring
    · simp [coeff,he]
  simp only [periodicEnergy,h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem tilted_measure {n : ℕ} (r : Fin n) (q u W : ℝ)
    (μ : Measure (RingIncrements n)) {H : (RingIncrements n) → ℝ} (hH : Measurable H) :
    (μ.withDensity (gibbsWeight (fun _ ↦ q) W H)).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (u*W*tilt r q y))) =
      ENNReal.ofReal (Real.exp (W*u*q)) •
        μ.withDensity (gibbsWeight (coeff r q u) W H) := by
  have hExp : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (u*W*tilt r q y))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_tilt r q).const_mul (u*W)))
  rw [← withDensity_mul μ (measurable_gibbsWeight (fun _ ↦ q) W hH) hExp,
    ← withDensity_smul _ (measurable_gibbsWeight _ W hH)]
  congr 1
  funext y
  change ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (Real.exp _) =
    ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (Real.exp _)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, ← Real.exp_add, tilt_energy]
  congr 2
  ring


end NHBandPoisson.DirectionRing

