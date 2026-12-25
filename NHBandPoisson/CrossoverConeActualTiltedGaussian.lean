module

public import NHBandPoisson.CrossoverConeActualOrbitalMoment
public import NHBandPoisson.CrossoverConeAdditiveOrbitSpectrum
public import NHBandPoisson.CrossoverConeMomentTransformUniqueness

/-! The reciprocal Weyl tilt of the actual rescaled log spectrum,
with additive Haar angles, is the standard Hermitian Gaussian times
the Weyl energy factor. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

@[expose] def crossoverConeScaledChamberOrbitalReadout {k : ℕ} (T : ℝ) (p : Y[k] × U[k]) : E[k] :=
  ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹ * p.1.val i),p.2)

theorem continuous_crossoverConeScaledChamberOrbitalReadout (k : ℕ) (T : ℝ) :
    Continuous (crossoverConeScaledChamberOrbitalReadout (k := k) T) := by
  have h : Continuous (fun p : Y[k] × U[k] ↦ fun i ↦ (Real.sqrt T)⁻¹ * p.1.val i) :=
    continuous_pi fun i ↦ ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst)).const_mul _
  exact continuous_ginibreHermitianOrbitalReadout.comp (h.prodMk continuous_snd)

@[expose] def crossoverConeActualTiltedLogOrbit (k : ℕ) (T : ℝ) : Measure E[k+1] :=
  let ν := crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1]))
  (((ν.withDensity (fun x : Y[k+1] ↦ crossoverConeReciprocalWeylTilt x.val)).prod
    (complexUnitaryHaar (Fin (k+1)))).map (crossoverConeScaledChamberOrbitalReadout T))

private theorem integral_exp_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : E) :
    (∫ x, Real.exp ⟪x,b⟫ ∂stdGaussian E) = Real.exp (‖b‖^2/2) := by
  let L := innerSL ℝ b
  have hL : Measurable L := L.continuous.measurable
  have hG := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian,innerSL_apply_norm] at hG
  have h : (fun x : E ↦ Real.exp ⟪x,b⟫) = Real.exp ∘ L := by
    funext x
    rw [Function.comp_apply,show L x = ⟪b,x⟫ from rfl,real_inner_comm]
  rw [h]
  change (∫ x, Real.exp (L x) ∂stdGaussian E) = _
  rw [← integral_map hL.aemeasurable Real.continuous_exp.aestronglyMeasurable,hG]
  have hI := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (‖b‖^2).toNNReal)) 1
  simp only [mgf,one_mul,zero_add,one_pow,mul_one,Real.coe_toNNReal _ (sq_nonneg ‖b‖)] at hI
  exact hI

set_option maxHeartbeats 4800000 in
theorem integral_exp_inner_crossoverConeActualTiltedLogOrbit {T : ℝ} (hT : 0<T) (k : ℕ)
    {b : E[k+1]} (hb : b ∈ crossoverConeSimpleOrbitalFrequencies (k+1)) :
    (∫ x, Real.exp ⟪x,b⟫ ∂crossoverConeActualTiltedLogOrbit k T) =
      Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)*Real.exp (‖b‖^2/2) := by
  obtain ⟨a,q,ha,haB⟩ := exists_strictMono_ginibreHermitianOrbitalReadout hb
  let z (i : Fin (k+1)) := (Real.sqrt T)⁻¹*a i
  let d (i : Fin (k+1)) : ℝ := (k:ℝ)/2-i.val
  let s (i : Fin (k+1)) := z i-d i
  let ν := crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1]))
  let H := complexUnitaryHaar (Fin (k+1))
  let S := crossoverConeScaledChamberOrbitalReadout (k := k+1) T
  let w (x : Y[k+1]) := crossoverConeReciprocalWeylTilt x.val
  let r (x : Y[k+1]) := (crossoverConeWeylRatio x.val)⁻¹
  let f (x : E[k+1]) := Real.exp ⟪x,b⟫
  let g (p : Y[k+1] × U[k+1]) := r p.1*f (S p)
  have hν : IsProbabilityMeasure ν := by
    unfold ν
    rw [← map_crossoverFreeWeylConeTerminalLaw_chamber hT k]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_crossoverConeChamberReadout (k+1)).aemeasurable).mpr inferInstance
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
  let F (x : Y[k+1]) := crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x.val) s
  have hMoment := integral_crossoverFreeWeylConeChamberKernel_identity_principalOrbital hT k s
  change (∫ x, F x ∂ν) = _ at hMoment
  have hFin : Integrable F ν := Integrable.of_integral_ne_zero (by rw [hMoment]; exact Real.exp_ne_zero _)
  have hEval (x : Y[k+1]) : (∫ u, g (x,u) ∂H) = F x := by
    change (∫ u, r x*f (S (x,u)) ∂H) = _
    rw [integral_const_mul]
    have hF (u : U[k+1]) : f (S (x,u)) =
        Real.exp ⟪ginibreHermitianOrbitalReadout (x.val,u),ginibreHermitianOrbitalReadout (z,q)⟫ := by
      unfold f S crossoverConeScaledChamberOrbitalReadout
      rw [ginibreHermitianOrbitalReadout_smul,haB,real_inner_smul_left,← real_inner_smul_right]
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
    mul_nonneg (inv_nonneg.mpr (one_le_crossoverConeWeylRatio p.1.val |>.trans' zero_le_one))
      (Real.exp_nonneg _)
  have hIg : Integrable g (ν.prod H) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x ↦ ?_,?_⟩
    · have hc := hg.comp (continuous_const.prodMk continuous_id : Continuous (fun u : U[k+1] ↦ (x,u)))
      exact hc.integrable_of_hasCompactSupport isClosed_closure.isCompact
    · simp_rw [Real.norm_of_nonneg (hNonneg _),hEval]
      exact hFin
  let B := (ν.withDensity w).prod H
  change (∫ x, f x ∂B.map S) = _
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
  rw [hMoment,← Real.exp_add]
  congr 1
  have hZero : (∑ i, (d i)^2) = ginibreWeylZeroEnergy (k+1) := by
    unfold ginibreWeylZeroEnergy ginibreWeylFrequencyCenter d
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hN : ‖b‖^2 = ∑ i, (a i)^2 := by
    rw [haB]
    exact norm_sq_ginibreHermitianOrbital_frequency _ (isHermitian_ginibreHermitianOrbitalMatrix a q) q a rfl
  have hZ : T*(∑ i, (z i)^2) = ∑ i, (a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold z
    rw [mul_pow,inv_pow,Real.sq_sqrt hT.le,← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]
  have hShift (i : Fin (k+1)) : s i+d i=z i := by unfold s; abel
  change T/2*(∑ i, ((s i+d i)^2-(d i)^2)) = _
  simp_rw [hShift,Finset.sum_sub_distrib,hZero,hN]
  linarith only [hZ]

set_option maxHeartbeats 2300000 in
theorem crossoverConeActualTiltedLogOrbit_eq_stdGaussian {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverConeActualTiltedLogOrbit k T =
      ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)) • stdGaussian E[k+1] := by
  let ν := crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1]))
  let w (x : Y[k+1]) := crossoverConeReciprocalWeylTilt x.val
  have hν : IsProbabilityMeasure ν := by
    unfold ν
    rw [← map_crossoverFreeWeylConeTerminalLaw_chamber hT k]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_crossoverConeChamberReadout (k+1)).aemeasurable).mpr inferInstance
  have hOne : ∀ᵐ x ∂ν, w x ≤ (1:ℝ≥0∞) := ae_of_all ν fun x ↦
    crossoverConeReciprocalWeylTilt_le_one x.val
  have hW : ν.withDensity w ≤ ν := (withDensity_mono hOne).trans_eq withDensity_one
  have : IsFiniteMeasure (ν.withDensity w) := isFiniteMeasure_of_le ν hW
  let B := (ν.withDensity w).prod (complexUnitaryHaar (Fin (k+1)))
  let S := crossoverConeScaledChamberOrbitalReadout (k := k+1) T
  let μ := crossoverConeActualTiltedLogOrbit k T
  have : IsFiniteMeasure μ := by
    change IsFiniteMeasure (B.map S)
    exact Measure.isFiniteMeasure_map B S
  let m := Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)
  let η : Measure E[k+1] := ENNReal.ofReal m • stdGaussian E[k+1]
  have : IsFiniteMeasure η := by
    unfold η
    constructor
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top
  have hD := dense_crossoverConeSimpleOrbitalFrequencies (k+1)
  have hRef (b : E[k+1]) : (∫ x, Real.exp ⟪x,b⟫ ∂η) = m*Real.exp (‖b‖^2/2) := by
    unfold η
    rw [integral_smul_measure,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul,
      integral_exp_inner_stdGaussian]
  have hμ : μ ≠ 0 := by
    intro h
    obtain ⟨b,hb⟩ := hD.nonempty
    have hbInt := integral_exp_inner_crossoverConeActualTiltedLogOrbit hT k hb
    change (∫ x, Real.exp ⟪x,b⟫ ∂μ) = m*Real.exp (‖b‖^2/2) at hbInt
    rw [h,integral_zero_measure] at hbInt
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hbInt.symm
  have hη : η ≠ 0 := by
    intro h
    have hbInt := hRef 0
    rw [h,integral_zero_measure] at hbInt
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hbInt.symm
  change μ = η
  refine measure_eq_of_dense_laplace_rays μ η hμ hη hD ?_
  intro b hb t ht
  have hB := smul_mem_crossoverConeSimpleOrbitalFrequencies hb ht
  have H₁ := integral_exp_inner_crossoverConeActualTiltedLogOrbit hT k hB
  have H₂ := hRef (t • b)
  simp only [real_inner_smul_right] at H₁ H₂
  have hNZ := (mul_pos (Real.exp_pos (-T*ginibreWeylZeroEnergy (k+1)/2))
    (Real.exp_pos (‖t • b‖^2/2))).ne'
  exact ⟨Integrable.of_integral_ne_zero (H₁.trans_ne hNZ),
    Integrable.of_integral_ne_zero (H₂.trans_ne hNZ),H₁.trans H₂.symm⟩

end NHBandPoisson
