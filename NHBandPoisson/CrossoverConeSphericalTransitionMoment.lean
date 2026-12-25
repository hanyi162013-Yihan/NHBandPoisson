module

public import NHBandPoisson.CrossoverConePrincipalTransitionMoment
public import Mathlib.MeasureTheory.Group.Integral

/-! The angular average of a principal power is a spherical test.
Its exact eigenvalue under every free cone transition is the Gaussian
principal moment factor. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "Y[" k "]" => CrossoverWeylChamber k

@[expose] def crossoverConePrincipalSphericalTest {k : ℕ} (s : V[k]) (Q : M[k]) : ℝ :=
  ∫ u : U[k], crossoverConePrincipalPower s (crossoverConeFactorCongruence u.val Q)
    ∂complexUnitaryHaar (Fin k)

private theorem measurable_crossoverConeUnitaryRotate (k : ℕ) :
    Measurable (fun p : U[k] × M[k] ↦ crossoverConeFactorCongruence p.1.val p.2) := by
  let U (u : U[k]) := u.val
  have hU : Continuous U := continuous_subtype_val
  change Measurable (fun p : U[k] × M[k] ↦ (U p.1*p.2)*(U p.1)ᴴ)
  exact measurable_matrixMul_complex
    (measurable_matrixMul_complex (hU.measurable.comp measurable_fst) measurable_snd)
    (hU.matrix_conjTranspose.measurable.comp measurable_fst)

theorem measurable_crossoverConePrincipalSphericalTest {k : ℕ} (s : V[k]) :
    Measurable (crossoverConePrincipalSphericalTest s) := by
  let G (p : U[k] × M[k]) := crossoverConePrincipalPower s
    (crossoverConeFactorCongruence p.1.val p.2)
  have hG : Measurable G := (measurable_crossoverConePrincipalPower s).comp
    (measurable_crossoverConeUnitaryRotate k)
  let F (p : M[k] × U[k]) := G (Prod.swap p)
  have hF : Measurable F := hG.comp measurable_swap
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := complexUnitaryHaar (Fin k))).measurable

private theorem continuous_crossoverConePrincipalPower_unitary {k : ℕ} (s : V[k]) (P : P[k]) :
    Continuous (fun u : U[k] ↦ crossoverConePrincipalPower s
      (crossoverConeFactorCongruence u.val P.val)) := by
  let F (u : U[k]) : M[k] := (u.val*P.val)*u.valᴴ
  have hU : Continuous (fun u : U[k] ↦ u.val) := continuous_subtype_val
  have hF : Continuous F := (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
  have hPD (u : U[k]) : F u ∈ {Q : M[k] | Q.PosDef} := by
    have hu : IsUnit u.val := Unitary.isUnit_coe
    exact hu.posDef_star_right_conjugate_iff.mpr P.property
  exact (continuousOn_crossoverConePrincipalPower s).comp_continuous hF hPD

theorem crossoverConePrincipalSphericalTest_pos {k : ℕ} (s : V[k]) (P : P[k]) :
    0 < crossoverConePrincipalSphericalTest s P.val := by
  let f (u : U[k]) := crossoverConePrincipalPower s (crossoverConeFactorCongruence u.val P.val)
  let H := complexUnitaryHaar (Fin k)
  have hf : Integrable f H := (continuous_crossoverConePrincipalPower_unitary s P).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hSupp : support f = univ := eq_univ_of_forall fun u ↦ (crossoverConePrincipalPower_pos s _).ne'
  change 0 < ∫ u, f u ∂H
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ (crossoverConePrincipalPower_pos s _).le) hf,
    hSupp,measure_univ]
  exact zero_lt_one

set_option maxHeartbeats 3100000 in
theorem integral_crossoverFreeWeylConeKernel_principalSphericalTest {T : ℝ}
    (hT : 0<T) (k : ℕ) (P : P[k+1]) (s : V[k+1]) :
    (∫ Q, crossoverConePrincipalSphericalTest s Q.val ∂crossoverFreeWeylConeKernel T k P) =
      crossoverConePrincipalSphericalTest s P.val * crossoverConePrincipalMomentFactor k T s := by
  let A := crossoverPositiveConeCholeskyFactor k P
  let F : M[k+1] → M[k+1] := crossoverConeFactorCongruence A
  let g := crossoverConePrincipalPower s
  let φ := crossoverConePrincipalSphericalTest s
  let c := crossoverConePrincipalMomentFactor k T s
  let H := complexUnitaryHaar (Fin (k+1))
  let μ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let G (u : U[k+1]) (Q : M[k+1]) := g (crossoverConeFactorCongruence u.val (F Q))
  let R (u : U[k+1]) := g (crossoverConeFactorCongruence u.val P.val)
  let C (u : U[k+1]) := u.val*A
  have hF : Measurable F := measurable_crossoverConeFactorCongruence A
  have hg : Measurable g := measurable_crossoverConePrincipalPower s
  have hφ : Measurable φ := measurable_crossoverConePrincipalSphericalTest s
  have hA : A*Aᴴ=P.val := crossoverPositiveConeCholeskyFactor_gram k P
  have hAu : IsUnit A := isUnit_of_mul_isUnit_left (hA.symm ▸ P.property.isUnit)
  have hc : 0<c := crossoverConePrincipalMomentFactor_pos k T s
  have hR : Continuous R := continuous_crossoverConePrincipalPower_unitary s P
  have hG : Measurable (uncurry G) := hg.comp
    ((measurable_crossoverConeUnitaryRotate (k+1)).comp (measurable_id.prodMap hF))
  have hInn (u : U[k+1]) : (∫ Q, G u Q ∂μ) = R u*c := by
    have hCu : IsUnit (C u) := Unitary.isUnit_coe.mul hAu
    have hC (Q : M[k+1]) : G u Q = g (crossoverConeFactorCongruence (C u) Q) := by
      exact congrArg g (congrFun (crossoverConeFactorCongruence_comp u.val A) Q)
    have hGram : C u*(C u)ᴴ = crossoverConeFactorCongruence u.val P.val := by
      change (u.val*A)*(u.val*A)ᴴ = (u.val*P.val)*u.valᴴ
      rw [←hA,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hC]
    rw [integral_crossoverFreeWeylConeTerminalLaw_principalPower_factor hT k (C u) hCu s,hGram]
  have hInt : Integrable (uncurry G) (H.prod μ) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun u ↦ Integrable.of_integral_ne_zero (by
        change (∫ Q, G u Q ∂μ) ≠ 0
        rw [hInn]
        exact mul_ne_zero (crossoverConePrincipalPower_pos s _).ne' hc.ne')
    · have hEq (u : U[k+1]) : (∫ Q, ‖G u Q‖ ∂μ) = ∫ Q, G u Q ∂μ := by
        apply integral_congr_ae
        filter_upwards with Q
        exact Real.norm_of_nonneg (crossoverConePrincipalPower_pos s _).le
      change Integrable (fun u ↦ ∫ Q, ‖G u Q‖ ∂μ) H
      simp_rw [hEq,hInn]
      exact (hR.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ Q : P[k+1], φ Q.val ∂crossoverFreeWeylConeKernel T k P) = φ P.val*c
  rw [← integral_map measurable_subtype_coe.aemeasurable hφ.aestronglyMeasurable,
    map_val_crossoverFreeWeylConeKernel hT k P]
  change (∫ Q, φ Q ∂μ.map F) = _
  rw [integral_map hF.aemeasurable hφ.aestronglyMeasurable]
  change (∫ Q, ∫ u, G u Q ∂H ∂μ) = (∫ u, R u ∂H)*c
  rw [← integral_integral_swap hInt]
  simp_rw [hInn]
  rw [integral_mul_const]

theorem crossoverConePrincipalSphericalTest_orbital {k : ℕ} (s x : V[k]) (v : U[k]) :
    crossoverConePrincipalSphericalTest s (crossoverConeOrbitalReadout k (x,v)) =
      crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x) s := by
  unfold crossoverConePrincipalSphericalTest
  rw [crossoverConePrincipalOrbitalIntegral_eq_hermitianOrbitalIntegral]
  let f (u : U[k]) := crossoverConePrincipalPower s (crossoverConeOrbitalReadout k (x,u))
  have hF (u : U[k]) : crossoverConePrincipalPower s
      (crossoverConeFactorCongruence u.val (crossoverConeOrbitalReadout k (x,v))) = f (u*v) :=
    congrArg (crossoverConePrincipalPower s) (crossoverConeUnitary_congruence_orbitalReadout x u v)
  simp_rw [hF]
  exact integral_mul_right_eq_self f v

theorem integral_crossoverFreeWeylConeChamberKernel_principalOrbital {T : ℝ}
    (hT : 0<T) (k : ℕ) (P : P[k+1]) (s : V[k+1]) :
    (∫ x : Y[k+1], crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x.val) s
      ∂crossoverFreeWeylConeChamberKernel k T P) =
      crossoverConePrincipalSphericalTest s P.val * crossoverConePrincipalMomentFactor k T s := by
  let A := crossoverConeChamberReadout (k+1)
  let μ := crossoverFreeWeylConeKernel T k P
  let e : P[k+1] → M[k+1] := Subtype.val
  let f (x : Y[k+1]) := crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x.val) s
  have hA : Measurable A := measurable_crossoverConeChamberReadout (k+1)
  have he : Measurable e := measurable_subtype_coe
  let b (x : Y[k+1]) (i : Fin (k+1)) := Real.exp (x.val i)
  have hb : Measurable b := by
    apply Measurable.of_eval
    intro i
    exact Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  have hf : Measurable f := (measurable_crossoverConePrincipalOrbitalIntegral s).comp hb
  rw [crossoverFreeWeylConeChamberKernel_apply,Measure.map_map hA he]
  change (∫ x, f x ∂μ.map (A ∘ e)) = _
  rw [integral_map (hA.comp he).aemeasurable hf.aestronglyMeasurable]
  rw [← integral_crossoverFreeWeylConeKernel_principalSphericalTest hT k P s]
  apply integral_congr_ae
  filter_upwards [ae_crossoverFreeWeylConeKernel_strictLogSpectrum hT k P] with Q hQ
  obtain ⟨u,hu⟩ := exists_crossoverConeOrbitalReadout_chamber Q.val Q.property hQ
  change crossoverConePrincipalOrbitalIntegral (Real.exp ∘ (A Q.val).val) s =
    crossoverConePrincipalSphericalTest s Q.val
  nth_rw 2 [← hu]
  exact (crossoverConePrincipalSphericalTest_orbital s (A Q.val).val u).symm

end NHBandPoisson
