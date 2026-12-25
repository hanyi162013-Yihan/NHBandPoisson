module

public import NHBandPoisson.CrossoverBulkHeatStrictHaarTests
public import NHBandPoisson.CrossoverCenterCanonicalLimit

/-! Identification of the signed bulk continuum integrals with the
canonical center integrand evaluated at the effective aspect ratio. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology NNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "Ω[" k "]" => (G[k]×I[k])×(P[k]×X[k])

theorem crossoverBrownianTime_effectiveRatio_eq_bulkHeatTime (τ : ℝ) (a : ℂ) :
    crossoverBrownianTime (crossoverEffectiveRatio τ a)=τ/(2*(1-‖a‖^2)/3) := by
  rw [crossoverBrownianTime_effectiveRatio,div_div_eq_mul_div]
  ring

theorem crossoverCenterContinuumSourceAt_eq_bulk_weights {k : ℕ}
    (d : F[k]→ℂ) (z : Ω[k]) (hLoop : z.2.1∈crossoverSourceCompactBasedLoopSet (k+1)) :
    crossoverCenterContinuumSourceAt d z=
      crossoverSourceCompactAnchoredOrbitalWeight z.1.1 (Matrix.diagonal d) z.2.1*
        crossoverSourcePositiveContinuumWeight (schurFlagUpperOfSpectral d z.1.2) z.2.2 := by
  have hNorm (s : unitInterval) : ‖z.2.1 s‖≤Real.sqrt ((k+1:ℕ):ℝ) := by
    obtain ⟨u,hu⟩ := hLoop.1 s
    exact (congrArg norm hu.symm).trans (norm_crossoverCompactUnitaryEmbedding _ u) |>.le
  rw [crossoverSourceCompactAnchoredOrbitalWeight_eq_exp_of_norm _ _ _ hNorm]
  change Complex.exp (crossoverCenterAngularContinuumAction z.1.1 d z.2.1-
    (crossoverSourcePositiveContinuumCost (schurFlagUpperOfSpectral d z.1.2) z.2.2:ℂ)) =
    Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent z.1.1 (Matrix.diagonal d) z.2.1) *
      (Real.exp (-crossoverSourcePositiveContinuumCost (schurFlagUpperOfSpectral d z.1.2) z.2.2):ℂ)
  rw [Complex.exp_sub,Complex.ofReal_exp,Complex.ofReal_neg,Complex.exp_neg,div_eq_mul_inv]
  rfl

theorem integrable_crossoverCenterCanonicalContinuumPin (k : ℕ) {τ : ℝ} (hτ : 0<τ) (d : F[k]→ℂ) :
    let hT : 0<τ/(2/3) := div_pos hτ (by norm_num)
    let B := crossoverCenterCompactBridge k hT
    let A := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
    Integrable (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z)
      (((complexUnitaryHaar F[k]).prod η).prod ((B:Measure P[k]).prod (A:Measure X[k]))) := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ
  exact (crossoverCenterCanonicalLimit_convergence k L id hL tendsto_id hτ hRatio).1 d

set_option maxHeartbeats 2500000 in
theorem integral_crossoverBulkContinuumMark_eq_center {k : ℕ} {τ : ℝ} (hτ : 0<τ)
    (d : F[k]→ℂ) (η : Measure I[k]) [SFinite η]
    (hη : η≤(ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • volume)
    (f : ℂ→ℂ) (hf : Measurable f) (hF : ∀ z,‖f z‖≤‖z‖)
    (v : ℂ) (cP : ℝ≥0) (cU : ℝ) :
    let hT : 0<τ/(2/3) := div_pos hτ (by norm_num)
    let B := crossoverCenterCompactBridge k hT
    let A := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let H := complexUnitaryHaar F[k]
    (∀ᵐ y ∂(B:Measure P[k]),y∈crossoverSourceCompactBasedLoopSet (k+1)) →
    (∫ s,∫ u,v*(∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
      ((crossoverSourceCompactAnchoredOrbitalWeight u (Matrix.diagonal d) y*
        crossoverSourcePositiveContinuumWeight (schurFlagUpperOfSpectral d s) x)*
        f (crossoverCenterContinuumBorderAt τ d ((u,s),(y,x)))) ∂(B:Measure P[k]))
      ∂((cP:ℝ≥0∞) • (A:Measure X[k]))) ∂H ∂η) =
      (v*(cU:ℂ)*(cP:ℂ))*(∫ z,crossoverCenterContinuumWindingSource d z*
        f (crossoverCenterContinuumBorderAt τ d z)
        ∂((H.prod η).prod ((B:Measure P[k]).prod (A:Measure X[k])))) := by
  intro hT B A H hLoop
  let μ := (H.prod η).prod ((B:Measure P[k]).prod (A:Measure X[k]))
  let w (z : Ω[k]) := crossoverCenterContinuumWindingSource d z*f (crossoverCenterContinuumBorderAt τ d z)
  have hw : Integrable w μ := by
    have hInt := integrable_crossoverCenterCanonicalContinuumPin k hτ d
    have hμ : μ≤((H.prod _).prod ((B:Measure P[k]).prod (A:Measure X[k]))) :=
      Measure.prod_mono (Measure.prod_mono le_rfl hη) le_rfl
    refine (hInt.mono_measure hμ).norm.mono' ?_ (.of_forall fun z ↦ ?_)
    · exact ((continuous_crossoverCenterContinuumWindingSource d).measurable.mul
        (hf.comp (continuous_crossoverCenterContinuumBorderAt τ d).measurable)).aestronglyMeasurable
    · change ‖w z‖≤‖crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z‖
      dsimp only [w]
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
  let W (p : G[k]×I[k]) := ∫ b,w (p,b) ∂(B:Measure P[k]).prod (A:Measure X[k])
  rw [integral_prod w hw]
  change _=(v*(cU:ℂ)*(cP:ℂ))*(∫ p,W p ∂H.prod η)
  rw [← integral_const_mul,integral_prod_symm _ (hw.integral_prod_left.const_mul _)]
  apply integral_congr_ae
  have hSec : ∀ᵐ s ∂η,∀ᵐ u ∂H,Integrable (fun b ↦ w ((u,s),b)) ((B:Measure P[k]).prod (A:Measure X[k])) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hw.prod_right_ae)
  filter_upwards [hSec] with s hs
  apply integral_congr_ae
  filter_upwards [hs] with u hu
  have hIter := integral_prod_symm (fun b ↦ w ((u,s),b)) hu
  rw [hIter]
  rw [integral_smul_measure,ENNReal.coe_toReal,Complex.real_smul]
  simp only [integral_const_mul, mul_assoc]
  congr 1
  rw [mul_left_comm (cP:ℂ) (cU:ℂ)]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards [hLoop] with y hy
  unfold w crossoverCenterContinuumWindingSource
  rw [crossoverCenterContinuumSourceAt_eq_bulk_weights d ((u,s),(y,x)) hy]
  ring

end NHBandPoisson
