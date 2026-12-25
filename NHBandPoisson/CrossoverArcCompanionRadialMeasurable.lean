module

public import NHBandPoisson.CrossoverArcPhysicalRadialMean
public import NHBandPoisson.CrossoverArcCenterCanonicalRadialMeasurable

/-! The site-dependent radial means in the exact companion integral are
measurable functions of the angular reference sample. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => RingIncrements (l+1)×(Fin (l+1)→ℝ)

theorem measurable_crossoverArcCompanionRadialMoment
    (k p : ℕ) (a g : J→ℂ) (w : ℂ) (i : J) :
    Measurable (fun y ↦ crossoverArcCompanionRadialMoment k p a g w y i) := by
  let q : ℂ := (‖a i+w*g i‖^2:ℝ)
  let T (y : J→ℝ) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  have hT : Measurable T := by unfold T crossoverRankOneAngularFactor; fun_prop
  change Measurable (fun y ↦ crossoverRankOneRadialMoment k p (k+1:ℝ) q (T y))
  unfold crossoverRankOneRadialMoment
  have h : Measurable (fun x : (J→ℝ)×ℝ ↦ (q+T x.1*(x.2/(k+1):ℝ))^k*(x.2/(k+1):ℝ)^p) := by
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_crossoverArcCompanionRadialMean (k : ℕ) (a g : J→ℂ) (w : ℂ) :
    Measurable (crossoverArcCompanionRadialMean k a g w) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_crossoverArcCompanionRadialMoment k 1 a g w i).div
    (measurable_crossoverArcCompanionRadialMoment k 0 a g w i)

theorem measurable_crossoverArcCompanionRadialMean_on_centerReference
    (k : ℕ) (a g : J→ℂ) (w : ℂ) (W : ℝ) (m : ℤ) :
    Measurable (fun x : Ω ↦ crossoverArcCompanionRadialMean k a g w
      (fun i ↦ crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m)) := by
  exact (measurable_crossoverArcCompanionRadialMean k a g w).comp (measurable_pi_iff.mpr fun i ↦
    (((continuous_apply i).comp (continuous_crossoverRankOneScalarReference 0 W)).measurable.comp
      measurable_snd).add_const _)

end NHBandPoisson
