module

public import NHBandPoisson.CrossoverArcPhysicalSampledFields
public import NHBandPoisson.CrossoverArcBipartiteBridgeTransfer

/-! Using the unnormalized logarithmic mass avoids any positive-floor
cutoff in the sampled reference fields. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "PC" => C(unitInterval,ℂ)

def crossoverArcLogAngleFields (x : P×P) : PC×PC :=
  let z := crossoverComplexLogPath x.1 x.2
  (crossoverComplexExpPath z,crossoverComplexExpPath (-z))

theorem continuous_crossoverArcLogAngleFields : Continuous crossoverArcLogAngleFields :=
  (continuous_crossoverComplexExpPath.comp continuous_crossoverComplexLogPath).prodMk
    (continuous_crossoverComplexExpPath.comp continuous_crossoverComplexLogPath.neg)

theorem crossoverArcLogAngleFields_apply (x : P×P) (u : unitInterval) :
    ((crossoverArcLogAngleFields x).1 u,(crossoverArcLogAngleFields x).2 u)=
      (Complex.exp (x.1 u:ℂ)*conj (Complex.exp ((x.2 u:ℂ)*Complex.I)),
        Complex.exp ((x.2 u:ℂ)*Complex.I)/Complex.exp (x.1 u:ℂ)) := by
  change (Complex.exp ((x.1 u:ℂ)-(x.2 u:ℂ)*Complex.I),
    Complex.exp (-((x.1 u:ℂ)-(x.2 u:ℂ)*Complex.I)))=_
  apply Prod.ext
  · simp only [Complex.exp_sub]
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
      Complex.exp_neg,div_eq_mul_inv]
  · simp only [neg_sub,Complex.exp_sub]

theorem crossoverArcPathResponse_logBridge (r s : ℂ) (d : ℝ) (m : ℤ) (x : P×P) :
    crossoverArcPathResponse r s d (crossoverArcLogAngleFields (x.1,x.2+crossoverWindingPath m))=
      crossoverArcBridgeResponse r s d m x := by
  let f := crossoverArcLogAngleFields (x.1,x.2+crossoverWindingPath m)
  have hZ (u : unitInterval) :
      crossoverComplexLogPath x.1 (x.2+crossoverWindingPath m) u=-crossoverArcBridgePhase m x u := by
    change (x.1 u:ℂ)-((x.2+crossoverWindingPath m) u:ℂ)*Complex.I=_
    simp only [crossoverWindingPath,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.coe_mk,smul_eq_mul,crossoverArcBridgePhase]
    push_cast
    ring
  have h₁ (t : ℝ) : (crossoverArcSampledPathFields d f t).1=
      crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m x t) := by
    change crossoverArcIntervalMark d t*
      Complex.exp (crossoverComplexLogPath x.1 (x.2+crossoverWindingPath m)
        (Set.projIcc 0 1 zero_le_one t))=_
    rw [hZ,crossoverArcBridgePhaseOnLine]
  have h₂ (t : ℝ) : (crossoverArcSampledPathFields d f t).2=
      Complex.exp (crossoverArcBridgePhaseOnLine m x t) := by
    change Complex.exp (-crossoverComplexLogPath x.1 (x.2+crossoverWindingPath m)
      (Set.projIcc 0 1 zero_le_one t))=_
    rw [hZ,neg_neg,crossoverArcBridgePhaseOnLine]
  change crossoverArcBipartiteResponse r s (fun t ↦ (crossoverArcSampledPathFields d f t).1)
    (fun t ↦ (crossoverArcSampledPathFields d f t).2)=crossoverArcBridgeResponse r s d m x
  rw [funext h₁,funext h₂]
  rfl

end NHBandPoisson
