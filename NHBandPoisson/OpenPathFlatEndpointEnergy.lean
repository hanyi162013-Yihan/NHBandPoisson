module

public import NHBandPoisson.Energy

/-! The exact first two flat-profile derivatives of a boundary energy term. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def openPathEndpointEnergy (q a t : ℝ) : ℝ :=
  ratioEnergy q (1 + Real.exp (t * a))

theorem hasDerivAt_openPathEndpointEnergy (q a t : ℝ) :
    HasDerivAt (openPathEndpointEnergy q a)
      (ratioEnergySlope q (1 + Real.exp (t * a)) * (Real.exp (t * a) * a)) t := by
  have hE : HasDerivAt (fun s ↦ Real.exp (s * a)) (Real.exp (t * a) * a) t := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const a).exp
  exact (hasDerivAt_ratioEnergy (s := q) (by positivity : 1 + Real.exp (t * a) ≠ 0)).comp t
    (hE.const_add 1)

theorem hasDerivAt_openPathEndpointEnergy_at_flat (q a : ℝ) :
    HasDerivAt (openPathEndpointEnergy q a) (((2 - 3 * q) / 4) * a) 0 := by
  have hs : ratioEnergySlope q 2 = (2 - 3 * q) / 4 := by
    unfold ratioEnergySlope
    ring
  simpa only [zero_mul, Real.exp_zero, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, hs] using
    hasDerivAt_openPathEndpointEnergy q a 0

theorem hasDerivAt_deriv_openPathEndpointEnergy_at_flat (q a : ℝ) :
    HasDerivAt (deriv (openPathEndpointEnergy q a)) (a ^ 2 / 4) 0 := by
  have hs : deriv (openPathEndpointEnergy q a) =
      fun t ↦ ratioEnergySlope q (1 + Real.exp (t * a)) * (Real.exp (t * a) * a) :=
    funext fun t ↦ (hasDerivAt_openPathEndpointEnergy q a t).deriv
  rw [hs]
  have hE : HasDerivAt (fun s ↦ Real.exp (s * a)) (Real.exp (0 * a) * a) 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const a).exp
  have hS := (hasDerivAt_ratioEnergySlope (s := q)
    (by positivity : 1 + Real.exp (0 * a) ≠ 0)).comp (0 : ℝ) (hE.const_add 1)
  convert hS.mul (hE.mul_const a) using 1
  · rfl
  · norm_num [Function.comp_apply, ratioEnergySlope, ratioEnergyCurvature]
    ring

end NHBandPoisson
