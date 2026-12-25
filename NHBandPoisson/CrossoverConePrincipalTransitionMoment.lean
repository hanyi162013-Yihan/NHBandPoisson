module

public import NHBandPoisson.CrossoverConePrincipalPowerCongruence
public import NHBandPoisson.CrossoverConeFreePathThreeTimeHeat
public import NHBandPoisson.CrossoverConeActualOrbitalMoment

/-! Starting at a positive cone state multiplies its principal powers
by the exact Gaussian moment factor of a free Cholesky increment. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ

@[expose] def crossoverConePrincipalMomentFactor (k : ℕ) (T : ℝ) (s : V[k+1]) : ℝ :=
  Real.exp (T/2*∑ i, ((s i+((k:ℝ)/2-i.val))^2-((k:ℝ)/2-i.val)^2))

theorem crossoverConePrincipalMomentFactor_pos (k : ℕ) (T : ℝ) (s : V[k+1]) :
    0 < crossoverConePrincipalMomentFactor k T s := Real.exp_pos _

set_option maxHeartbeats 1400000 in
theorem integral_crossoverFreeWeylConeKernel_principalPower {T : ℝ}
    (hT : 0<T) (k : ℕ) (P : P[k+1]) (s : V[k+1]) :
    (∫ Q, crossoverConePrincipalPower s Q.val ∂crossoverFreeWeylConeKernel T k P) =
      crossoverConePrincipalPower s P.val * crossoverConePrincipalMomentFactor k T s := by
  let A := crossoverPositiveConeCholeskyFactor k P
  let p := (crossoverPositiveConeCholeskyChart k).symm P
  let I := crossoverConeDiagonalState (0:V[k+1])
  let μ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let ν := crossoverFreeWeylConeKernel T k I
  let f := crossoverConePrincipalPower s
  let F : M[k+1] → M[k+1] := crossoverConeFactorCongruence A
  let e : P[k+1] → M[k+1] := Subtype.val
  have hGram : A*Aᴴ=P.val := crossoverPositiveConeCholeskyFactor_gram k P
  have hAL : A.IsLowerTriangular := (crossoverCholeskyStateFromEndpoints_lower_and_diag k p).1
  have hA₀ (i : Fin (k+1)) : 0<A i i := by
    change (0:ℂ) < (crossoverCholeskyStateFromEndpoints k p).2 i i
    rw [(crossoverCholeskyStateFromEndpoints_lower_and_diag k p).2 i]
    exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
  have hf : Measurable f := measurable_crossoverConePrincipalPower s
  have hF : Measurable F := measurable_crossoverConeFactorCongruence A
  have he : Measurable e := measurable_subtype_coe
  have hI : ν.map e = μ := map_val_crossoverFreeWeylConeKernel_identity hT k
  have h₀ : (∫ Q, f (e Q) ∂ν) = crossoverConePrincipalMomentFactor k T s := by
    rw [← integral_map he.aemeasurable hf.aestronglyMeasurable,hI]
    exact integral_crossoverFreeWeylConeTerminalLaw_principalPower hT k s
  change (∫ Q, f (e Q) ∂crossoverFreeWeylConeKernel T k P) =
    f P.val*crossoverConePrincipalMomentFactor k T s
  rw [← integral_map he.aemeasurable hf.aestronglyMeasurable,map_val_crossoverFreeWeylConeKernel hT k P]
  change (∫ Q, f Q ∂μ.map F) = _
  rw [integral_map hF.aemeasurable hf.aestronglyMeasurable,← hI]
  change (∫ Q, (f ∘ F) Q ∂ν.map e) = _
  rw [integral_map he.aemeasurable (hf.comp hF).aestronglyMeasurable]
  calc
    _ = ∫ Q, f P.val*f (e Q) ∂ν := by
      apply integral_congr_ae
      filter_upwards with Q
      rw [← hGram]
      exact crossoverConePrincipalPower_congruence_of_lower s A hAL hA₀ Q
    _ = _ := by rw [integral_const_mul,h₀]

theorem integral_crossoverFreeWeylConeTerminalLaw_principalPower_factor {T : ℝ}
    (hT : 0<T) (k : ℕ) (A : M[k+1]) (hA : IsUnit A) (s : V[k+1]) :
    (∫ Q, crossoverConePrincipalPower s (crossoverConeFactorCongruence A Q)
      ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])) =
      crossoverConePrincipalPower s (A*Aᴴ) * crossoverConePrincipalMomentFactor k T s := by
  let F : M[k+1] → M[k+1] := crossoverConeFactorCongruence A
  let e : P[k+1] → M[k+1] := Subtype.val
  let f := crossoverConePrincipalPower s
  let P := crossoverConeGramLift A
  let μ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  have hf : Measurable f := measurable_crossoverConePrincipalPower s
  have hF : Measurable F := measurable_crossoverConeFactorCongruence A
  have he : Measurable e := measurable_subtype_coe
  have hMap : (crossoverFreeWeylConeKernel T k P).map e = μ.map F :=
    map_crossoverFreeWeylConeKernel_gram_eq_of_isUnit hT k A hA
  change (∫ Q, f (F Q) ∂μ) = f (A*Aᴴ) * crossoverConePrincipalMomentFactor k T s
  rw [← integral_map hF.aemeasurable hf.aestronglyMeasurable,← hMap,
    integral_map he.aemeasurable hf.aestronglyMeasurable,← crossoverConeGramLift_val hA]
  exact integral_crossoverFreeWeylConeKernel_principalPower hT k P s

end NHBandPoisson
