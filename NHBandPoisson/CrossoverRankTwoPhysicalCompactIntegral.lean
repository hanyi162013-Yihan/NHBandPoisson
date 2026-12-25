module

public import NHBandPoisson.CrossoverRankTwoPhysicalJointFields
public import NHBandPoisson.CrossoverSchurPinJointGaussianFubini

/-! The conditional Gaussian formula can be integrated over a random
positive frame and angular path on compact charts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped Kronecker Matrix.Norms.L2Operator NNReal

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "G" => ComplexUnitary F
local notation "State" => (C(unitInterval, F → ℝ) × C(unitInterval, F → F → ℂ))
local notation "Path" => C(unitInterval,EuclideanSpace ℂ P)
local notation "Ω" => State×Path
local notation "r" => Fintype.card N
local notation "PC" => C(unitInterval,Matrix (Fin r) (Fin r) ℂ)

set_option maxRecDepth 10000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 7200000 in
theorem crossoverRankTwoPhysical_joint_gaussian_fubini_compact
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) (hS : IsCompact S)
    (a : G) (c z w : ℂ) :
    let f := crossoverRankTwoJointDeterminant a c z w
    let g (q : (Ω × ℂ)) := Real.exp (-crossoverSourcePositiveContinuumCost !![z,q.2;0,w] q.1.1) • f q
    Integrable g ((μ.restrict S).prod volume) ∧
      (∫ u : ℂ,∫ x in S,g (x,u) ∂μ)=
        ∫ x in S,crossoverSchurPinPathMass z w x.1 •
          (∫ v,f (x,crossoverSchurPinSample (crossoverSchurPinPathCoefficients z w x.1) v)
            ∂circularGaussian 1) ∂μ := by
  intro f g
  have hs : MeasurableSet S := hS.isClosed.measurableSet
  let α (x : Ω) := crossoverSchurPinPathCoefficients z w x.1
  have hα : Continuous α := (continuous_crossoverSchurPinPathCoefficients z w).comp continuous_fst
  have hMin : ∃ p>0,∀ x∈S,p≤α x 3 := by
    by_cases hSE : S.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hSE ((continuous_apply 3).comp hα).continuousOn
      exact ⟨α x 3,crossoverSchurPinPathCoefficients_precision_pos z w x.1,fun y hy ↦ hmin hy⟩
    · exact ⟨1,zero_lt_one,fun x hx ↦ (hSE ⟨x,hx⟩).elim⟩
  obtain ⟨p,hp,hPrec⟩ := hMin
  obtain ⟨C,hC⟩ := (hS.image hα).isBounded.exists_norm_le
  have hCoeff : ∀ᵐ x ∂μ.restrict S,(∀ i,|α x i|≤C) ∧ p≤α x 3 := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ⟨fun i ↦ (norm_le_pi_norm (α x) i).trans (hC _ ⟨x,hx,rfl⟩),hPrec x hx⟩
  obtain ⟨K,b,hK,hBound⟩ := exists_crossoverRankTwoJointFields_growth a c z w S hS
  have hGrowth : ∀ᵐ x ∂μ.restrict S,∀ u,‖f (x,u)‖≤K*Real.exp (b*‖u‖) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact hBound x hx
  have hf : Measurable f := (continuous_crossoverRankTwoJointDeterminant a c z w).measurable
  have hP : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top μ S)
  have hCoeff' : ∀ᵐ x ∂μ.restrict S,
      (∀ i, |crossoverSchurPinPathCoefficients z w x.1 i| ≤ C) ∧
        p≤crossoverSchurPinPathCoefficients z w x.1 3 := hCoeff
  exact @crossoverSchurPin_joint_gaussian_fubini (μ.restrict S) hP z w f hf
    p C K b hp hK hCoeff' hGrowth

end NHBandPoisson
