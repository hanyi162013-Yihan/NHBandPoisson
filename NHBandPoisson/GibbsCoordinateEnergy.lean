module

public import NHBandPoisson.GibbsCoordinateMeasure
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The logarithmic disk boundary term decreases along the coordinate contraction. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def phaseGibbsDomain (J : Finset I) : Set (I → ℂ) :=
  {g | ∀ i ∈ J, ‖g i‖^2<1}

noncomputable def phaseGibbsEnergy (A : Matrix I I ℂ) (J : Finset I) (κ : ℝ) (g : I → ℂ) : ℝ :=
  phaseQuadraticEnergy A g+κ*∑ i ∈ J, phaseRadialRemainder (‖g i‖^2)

theorem norm_phaseScaleCoordinate_le (i j : I) {s : ℝ} (hs : 0≤s) (hs' : s≤1) (g : I → ℂ) :
    ‖phaseScaleCoordinate i s g j‖≤‖g j‖ := by
  by_cases h : j=i
  · subst j
    rw [phaseScaleCoordinate,Function.update_self,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_of_le_one_left (norm_nonneg _) hs'
  · simp [phaseScaleCoordinate,Function.update_of_ne h]

theorem phaseScaleCoordinate_mem_phaseGibbsDomain (J : Finset I) (i : I) {s : ℝ}
    (hs : 0≤s) (hs' : s≤1) {g : I → ℂ} (hg : g∈phaseGibbsDomain J) :
    phaseScaleCoordinate i s g∈phaseGibbsDomain J := by
  intro j hj
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseScaleCoordinate_le i j hs hs' g) 2).trans_lt (hg j hj)

theorem phaseGibbsEnergy_contraction_le (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (J : Finset I) {κ : ℝ} (hκ : 0≤κ) {g : I → ℂ} (hg : g∈phaseGibbsDomain J)
    (i : I) {ε s : ℝ} (hs₀ : 0≤s) (hs : 1-2*ε≤s) (hs' : s≤1) (hDiag : 0≤(A i i).re) :
    phaseGibbsEnergy A J κ (phaseScaleCoordinate i s g)≤
      phaseGibbsEnergy A J κ g-(1-s)*phaseGibbsInteraction A ε g i := by
  have hRad :
      (∑ j ∈ J, phaseRadialRemainder (‖phaseScaleCoordinate i s g j‖^2))≤
        ∑ j ∈ J, phaseRadialRemainder (‖g j‖^2) := by
    exact Finset.sum_le_sum (fun j hj ↦ phaseRadialRemainder_mono (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseScaleCoordinate_le i j hs₀ hs' g) 2)
      (hg j hj))
  have hQ := phaseQuadraticEnergy_contraction_le A hA g i hs hs' hDiag
  unfold phaseGibbsEnergy
  linarith only [add_le_add hQ (mul_le_mul_of_nonneg_left hRad hκ)]

theorem measurableSet_phaseGibbsDomain (J : Finset I) :
    MeasurableSet (phaseGibbsDomain J) := by
  have hMem : phaseGibbsDomain J = ⋂ i∈J, {g : I → ℂ | ‖g i‖^2<1} := by
    ext g
    simp [phaseGibbsDomain]
  rw [hMem]
  exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun _ ↦
    measurableSet_lt ((measurable_pi_apply i).norm.pow_const _) measurable_const))

theorem measurable_phaseGibbsEnergy (A : Matrix I I ℂ) (J : Finset I) (κ : ℝ) :
    Measurable (phaseGibbsEnergy A J κ) := by
  have hQ (i : I) : Measurable (fun g : I → ℂ ↦ (A*ᵥg) i) := by
    unfold Matrix.mulVec dotProduct
    exact Finset.measurable_fun_sum _ (fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  have hE : Measurable (phaseQuadraticEnergy A) :=
    Complex.continuous_re.measurable.comp
      (Finset.measurable_fun_sum _ (fun i _ ↦
        (Complex.continuous_conj.measurable.comp (measurable_pi_apply i)).mul (hQ i)))
  have hR : Measurable phaseRadialRemainder := by
    unfold phaseRadialRemainder
    exact measurable_id.neg.sub (Real.measurable_log.comp (measurable_const.sub measurable_id))
  exact hE.add (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦
    hR.comp ((measurable_pi_apply i).norm.pow_const _)))

theorem measurable_phaseGibbsInteraction (A : Matrix I I ℂ) (ε : ℝ) (i : I) :
    Measurable (fun g : I → ℂ ↦ phaseGibbsInteraction A ε g i) := by
  unfold phaseGibbsInteraction Matrix.mulVec dotProduct
  exact (measurable_const.mul (Complex.continuous_re.measurable.comp
    ((Complex.continuous_conj.measurable.comp (measurable_pi_apply i)).mul
      (Finset.measurable_fun_sum _ (fun j _ ↦ measurable_const.mul (measurable_pi_apply j)))))).sub
      (measurable_const.mul ((measurable_pi_apply i).norm.pow_const _))

end NHBandPoisson
