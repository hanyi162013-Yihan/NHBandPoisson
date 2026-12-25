module

public import NHBandPoisson.CrossoverConeSphericalTransitionMoment
public import NHBandPoisson.CrossoverConeActualTiltedGaussian

/-! The additive log orbit with reciprocal Weyl tilt turns spherical
transition moments into Laplace transforms. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

@[expose] def crossoverConeChamberTiltedLogOrbit {k : ℕ} (T : ℝ) (ν : Measure Y[k]) : Measure E[k] :=
  (((ν.withDensity (fun y ↦ crossoverConeReciprocalWeylTilt y.val)).prod
    (complexUnitaryHaar (Fin k))).map (crossoverConeScaledChamberOrbitalReadout T))

@[expose] def crossoverConeTransitionTiltedLogOrbit (k : ℕ) (T : ℝ) (P : P[k+1]) : Measure E[k+1] :=
  crossoverConeChamberTiltedLogOrbit T (crossoverFreeWeylConeChamberKernel k T P)

theorem isProbabilityMeasure_crossoverFreeWeylConeChamberKernel (k : ℕ) (T : ℝ) (P : P[k+1]) :
    IsProbabilityMeasure (crossoverFreeWeylConeChamberKernel k T P) := by
  let f := crossoverConeChamberReadout (k+1)
  have hf : Measurable f := measurable_crossoverConeChamberReadout (k+1)
  rw [crossoverFreeWeylConeChamberKernel_apply,Measure.map_map hf measurable_subtype_coe]
  exact (Measure.isProbabilityMeasure_map_iff (hf.comp measurable_subtype_coe).aemeasurable).mpr inferInstance

instance {k : ℕ} (T : ℝ) (ν : Measure Y[k]) [IsFiniteMeasure ν] :
    IsFiniteMeasure (crossoverConeChamberTiltedLogOrbit T ν) := by
  let w (x : Y[k]) := crossoverConeReciprocalWeylTilt x.val
  have hW : ν.withDensity w ≤ ν :=
    (withDensity_mono (ae_of_all ν fun x ↦ crossoverConeReciprocalWeylTilt_le_one x.val)).trans_eq withDensity_one
  have hFin : IsFiniteMeasure (ν.withDensity w) := isFiniteMeasure_of_le ν hW
  unfold crossoverConeChamberTiltedLogOrbit
  infer_instance

instance (k : ℕ) (T : ℝ) (P : P[k+1]) : IsFiniteMeasure (crossoverConeTransitionTiltedLogOrbit k T P) := by
  have hν := isProbabilityMeasure_crossoverFreeWeylConeChamberKernel k T P
  unfold crossoverConeTransitionTiltedLogOrbit
  infer_instance

set_option maxHeartbeats 3100000 in
private theorem integral_exp_inner_crossoverConeChamberTiltedLogOrbit {T : ℝ} (hT : 0<T)
    (k : ℕ) (ν : Measure Y[k+1]) [IsFiniteMeasure ν] (a : V[k+1]) (q : U[k+1]) (ha : StrictMono a) :
    let z (i : Fin (k+1)) := (Real.sqrt T)⁻¹*a i
    let s (i : Fin (k+1)) := z i-((k:ℝ)/2-i.val)
    Integrable (fun y : Y[k+1] ↦ crossoverConePrincipalOrbitalIntegral (Real.exp ∘ y.val) s) ν →
    (∫ x, Real.exp ⟪x,ginibreHermitianOrbitalReadout (a,q)⟫ ∂crossoverConeChamberTiltedLogOrbit T ν) =
       ∫ y : Y[k+1], crossoverConePrincipalOrbitalIntegral (Real.exp ∘ y.val) s ∂ν := by
  intro z s hFin
  let H := complexUnitaryHaar (Fin (k+1))
  let S := crossoverConeScaledChamberOrbitalReadout (k := k+1) T
  let w (y : Y[k+1]) := crossoverConeReciprocalWeylTilt y.val
  let r (y : Y[k+1]) := (crossoverConeWeylRatio y.val)⁻¹
  let b := ginibreHermitianOrbitalReadout (a,q)
  let f (x : E[k+1]) := Real.exp ⟪x,b⟫
  let g (p : Y[k+1] × U[k+1]) := r p.1*f (S p)
  let F (x : Y[k+1]) := crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x.val) s
  have hS : Continuous S := continuous_crossoverConeScaledChamberOrbitalReadout (k+1) T
  have hf : Continuous f := Real.continuous_exp.comp (continuous_id.inner continuous_const)
  have hr : Continuous r := ((continuous_crossoverConeWeylRatio (k+1)).comp continuous_subtype_val).inv₀
    fun x ↦ (crossoverConeWeylRatio_pos x.val).ne'
  have hg : Continuous g := (hr.comp continuous_fst).mul (hf.comp hS)
  have hw : Measurable w := (measurable_crossoverConeReciprocalWeylTilt (k+1)).comp measurable_subtype_coe
  have htop : ∀ᵐ p ∂ν.prod H, w p.1 < ⊤ := ae_of_all _ fun p ↦
    (crossoverConeReciprocalWeylTilt_le_one p.1.val).trans_lt ENNReal.one_lt_top
  have hsqrt : 0<Real.sqrt T := Real.sqrt_pos.mpr hT
  have hz : StrictMono z := fun i j hij ↦ mul_lt_mul_of_pos_left (ha hij) (inv_pos.mpr hsqrt)
  have hEval (x : Y[k+1]) : (∫ u, g (x,u) ∂H) = F x := by
    change (∫ u, r x*f (S (x,u)) ∂H) = _
    rw [integral_const_mul]
    have hF (u : U[k+1]) : f (S (x,u)) =
        Real.exp ⟪ginibreHermitianOrbitalReadout (x.val,u),ginibreHermitianOrbitalReadout (z,q)⟫ := by
      unfold f S crossoverConeScaledChamberOrbitalReadout
      rw [ginibreHermitianOrbitalReadout_smul,real_inner_smul_left,← real_inner_smul_right]
      exact congrArg Real.exp (congrArg (fun b' ↦
        ⟪ginibreHermitianOrbitalReadout (x.val,u),b'⟫)
          (ginibreHermitianOrbitalReadout_smul _ a q).symm)
    have hInt : (∫ u, f (S (x,u)) ∂H) = ginibreOrbitalRealIntegral x.val z := by
      calc
        _ = ∫ u : U[k+1], Real.exp ⟪ginibreHermitianOrbitalReadout (x.val,u),
            ginibreHermitianOrbitalReadout (z,q)⟫ ∂H :=
          integral_congr_ae (ae_of_all _ hF)
        _ = _ := integral_exp_inner_ginibreHermitianOrbitalReadout x.val z q
    rw [hInt]
    exact (crossoverConePrincipalOrbitalIntegral_eq_hciz x.val z x.property hz).symm
  have hNonneg (p : Y[k+1] × U[k+1]) : 0 ≤ g p :=
    mul_nonneg (inv_nonneg.mpr (crossoverConeWeylRatio_pos p.1.val).le) (Real.exp_nonneg _)
  have hIg : Integrable g (ν.prod H) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x ↦ ?_,?_⟩
    · have hc := hg.comp (continuous_const.prodMk continuous_id : Continuous (fun u : U[k+1] ↦ (x,u)))
      exact hc.integrable_of_hasCompactSupport isClosed_closure.isCompact
    · simp_rw [Real.norm_of_nonneg (hNonneg _),hEval]
      exact hFin
  change (∫ x, f x ∂((ν.withDensity w).prod H).map S) = _
  rw [integral_map hS.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, f (S p) ∂(ν.withDensity w).prod H) = _
  have hwM : Measurable (fun p : Y[k+1] × U[k+1] ↦ w p.1) := hw.comp measurable_fst
  rw [prod_withDensity_left hw,integral_withDensity_eq_integral_toReal_smul
      hwM htop (fun p ↦ f (S p))]
  have hwR (p : Y[k+1] × U[k+1]) : (w p.1).toReal • f (S p) = g p := by
    change (crossoverConeReciprocalWeylTilt p.1.val).toReal * f (S p) = r p.1*f (S p)
    rw [crossoverConeReciprocalWeylTilt_toReal]
  simp_rw [hwR]
  rw [integral_prod _ hIg]
  simp_rw [hEval]
  rfl

set_option maxHeartbeats 2000000 in
theorem integral_exp_inner_crossoverConeTransitionTiltedLogOrbit {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) (a : V[k+1]) (q : U[k+1]) (ha : StrictMono a) :
    let z (i : Fin (k+1)) := (Real.sqrt T)⁻¹*a i
    let s (i : Fin (k+1)) := z i-((k:ℝ)/2-i.val)
    let b := ginibreHermitianOrbitalReadout (a,q)
    (∫ x, Real.exp ⟪x,b⟫ ∂crossoverConeTransitionTiltedLogOrbit k T P) =
      crossoverConePrincipalSphericalTest s P.val *
        (Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)*Real.exp (‖b‖^2/2)) := by
  intro z s b
  let ν := crossoverFreeWeylConeChamberKernel k T P
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_crossoverFreeWeylConeChamberKernel k T P
  have hMoment := integral_crossoverFreeWeylConeChamberKernel_principalOrbital hT k P s
  have hFin : Integrable (fun y : Y[k+1] ↦ crossoverConePrincipalOrbitalIntegral (Real.exp ∘ y.val) s) ν := by
    apply Integrable.of_integral_ne_zero
    change (∫ y : Y[k+1], crossoverConePrincipalOrbitalIntegral (Real.exp ∘ y.val) s
      ∂crossoverFreeWeylConeChamberKernel k T P) ≠ 0
    rw [hMoment]
    exact mul_ne_zero (crossoverConePrincipalSphericalTest_pos s P).ne'
      (crossoverConePrincipalMomentFactor_pos k T s).ne'
  unfold crossoverConeTransitionTiltedLogOrbit
  rw [integral_exp_inner_crossoverConeChamberTiltedLogOrbit hT k ν a q ha hFin,hMoment]
  congr 1
  unfold crossoverConePrincipalMomentFactor
  rw [← Real.exp_add]
  congr 1
  let d (i : Fin (k+1)) : ℝ := (k:ℝ)/2-i.val
  have hZero : (∑ i, (d i)^2) = ginibreWeylZeroEnergy (k+1) := by
    unfold ginibreWeylZeroEnergy ginibreWeylFrequencyCenter d
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hN : ‖b‖^2 = ∑ i, (a i)^2 :=
    norm_sq_ginibreHermitianOrbital_frequency _ (isHermitian_ginibreHermitianOrbitalMatrix a q) q a rfl
  have hZ : T*(∑ i, (z i)^2) = ∑ i, (a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold z
    rw [mul_pow,inv_pow,Real.sq_sqrt hT.le,← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]
  have hShift (i : Fin (k+1)) : s i+d i=z i := by unfold s d; abel
  change T/2*(∑ i, ((s i+d i)^2-(d i)^2)) = _
  simp_rw [hShift,Finset.sum_sub_distrib,hZero,hN]
  linarith only [hZ]

end NHBandPoisson
