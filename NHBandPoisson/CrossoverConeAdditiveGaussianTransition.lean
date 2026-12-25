module

public import NHBandPoisson.CrossoverConeTransitionTiltedMoment

/-! At a strictly ordered diagonal start, the reciprocal Weyl tilt of
the rescaled log orbit is an additive Haar orbit plus a standard
Hermitian Gaussian, with its exact scalar mass. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Unitary
open scoped ENNReal InnerProductSpace RealInnerProductSpace Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
local notation "Y[" k "]" => CrossoverWeylChamber k

@[expose] def crossoverConeAdditiveGaussianFromSpectrum {k : ℕ} (T : ℝ) (x : V[k]) : Measure E[k] :=
  ((complexUnitaryHaar (Fin k)).prod (stdGaussian E[k])).map
    (fun p : U[k] × E[k] ↦
      ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),p.1) + p.2)

instance {k : ℕ} (T : ℝ) (x : V[k]) :
    IsProbabilityMeasure (crossoverConeAdditiveGaussianFromSpectrum T x) := by
  unfold crossoverConeAdditiveGaussianFromSpectrum
  let A (u : U[k]) := ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),u)
  have hA : Continuous A := continuous_ginibreHermitianOrbitalReadout.comp
    (continuous_const.prodMk continuous_id)
  have hF : Continuous (fun p : U[k] × E[k] ↦ A p.1+p.2) := (hA.comp continuous_fst).add continuous_snd
  exact (Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).mpr inferInstance

private theorem integral_exp_inner_stdGaussian_simple {T : ℝ} (hT : 0<T)
    (k : ℕ) {b : E[k+1]} (hb : b ∈ crossoverConeSimpleOrbitalFrequencies (k+1)) :
    (∫ y, Real.exp ⟪y,b⟫ ∂stdGaussian E[k+1]) = Real.exp (‖b‖^2/2) := by
  have h := integral_exp_inner_crossoverConeActualTiltedLogOrbit hT k hb
  rw [crossoverConeActualTiltedLogOrbit_eq_stdGaussian hT k,integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul] at h
  exact mul_left_cancel₀ (Real.exp_ne_zero _) h

set_option maxHeartbeats 1700000 in
theorem integral_exp_inner_crossoverConeAdditiveGaussianFromSpectrum {T : ℝ} (hT : 0<T) (k : ℕ)
    (x a : V[k+1]) (u : U[k+1])
    (hb : ginibreHermitianOrbitalReadout (a,u) ∈ crossoverConeSimpleOrbitalFrequencies (k+1)) :
    let z (i : Fin (k+1)) := (Real.sqrt T)⁻¹*a i
    let b := ginibreHermitianOrbitalReadout (a,u)
    (∫ y, Real.exp ⟪y,b⟫ ∂crossoverConeAdditiveGaussianFromSpectrum T x) =
      ginibreOrbitalRealIntegral x z * Real.exp (‖b‖^2/2) := by
  intro z b
  let m := complexUnitaryHaar (Fin (k+1))
  let γ := stdGaussian E[k+1]
  let f (y : E[k+1]) := Real.exp ⟪y,b⟫
  let A (q : U[k+1]) := ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),q)
  let F (p : U[k+1] × E[k+1]) := A p.1 + p.2
  have hf : Continuous f := Real.continuous_exp.comp (continuous_id.inner continuous_const)
  have hA : Continuous A := continuous_ginibreHermitianOrbitalReadout.comp
    (continuous_const.prodMk continuous_id)
  have hF : Continuous F := (hA.comp continuous_fst).add continuous_snd
  have hG : (∫ y, f y ∂γ) = Real.exp (‖b‖^2/2) :=
    integral_exp_inner_stdGaussian_simple hT k hb
  have hEq (q : U[k+1]) : f (A q) =
      Real.exp ⟪ginibreHermitianOrbitalReadout (x,q),ginibreHermitianOrbitalReadout (z,u)⟫ := by
    unfold f A
    rw [ginibreHermitianOrbitalReadout_smul,real_inner_smul_left,← real_inner_smul_right]
    exact congrArg Real.exp (congrArg (fun b' ↦ ⟪ginibreHermitianOrbitalReadout (x,q),b'⟫)
      (ginibreHermitianOrbitalReadout_smul _ a u).symm)
  have hH : (∫ q, f (A q) ∂m) = ginibreOrbitalRealIntegral x z := by
    simp_rw [hEq]
    exact integral_exp_inner_ginibreHermitianOrbitalReadout x z u
  change (∫ y, f y ∂(m.prod γ).map F) = _
  rw [integral_map hF.measurable.aemeasurable hf.aestronglyMeasurable]
  have hAdd (p : U[k+1] × E[k+1]) : f (F p) = f (A p.1)*f p.2 := by
    unfold f F
    rw [inner_add_left,Real.exp_add]
  simp_rw [hAdd]
  change (∫ p, (f ∘ A) p.1*f p.2 ∂m.prod γ) = _
  rw [integral_prod_mul,hG]
  congr 1

private theorem crossoverConePrincipalSphericalTest_diagonal {k : ℕ} (s x : V[k]) :
    crossoverConePrincipalSphericalTest s (crossoverConeDiagonalState x).val =
      crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x) s := by
  have h : crossoverConeOrbitalReadout k (x,(1:U[k])) = (crossoverConeDiagonalState x).val := by
    unfold crossoverConeOrbitalReadout ginibreHermitianOrbitalMatrix crossoverConeDiagonalState
    rw [Unitary.conjStarAlgAut_apply]
    change (1:Matrix (Fin k) (Fin k) ℂ) * _ * star (1:Matrix (Fin k) (Fin k) ℂ) = _
    simp
  rw [← h,crossoverConePrincipalSphericalTest_orbital]

set_option maxHeartbeats 1600000 in
private theorem integral_exp_inner_crossoverConeTransitionTiltedLogOrbit_diagonal {T : ℝ} (hT : 0<T)
    (k : ℕ) (x a : V[k+1]) (u : U[k+1]) (hx : StrictMono x) (ha : StrictMono a)
    (hb : ginibreHermitianOrbitalReadout (a,u) ∈ crossoverConeSimpleOrbitalFrequencies (k+1)) :
    let b := ginibreHermitianOrbitalReadout (a,u)
    (∫ y, Real.exp ⟪y,b⟫ ∂crossoverConeTransitionTiltedLogOrbit k T (crossoverConeDiagonalState x)) =
      (Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)/crossoverConeWeylRatio x) *
        (∫ y, Real.exp ⟪y,b⟫ ∂crossoverConeAdditiveGaussianFromSpectrum T x) := by
  intro b
  let z (i : Fin (k+1)) := (Real.sqrt T)⁻¹*a i
  have hz : StrictMono z := fun i j hij ↦ mul_lt_mul_of_pos_left (ha hij) (inv_pos.mpr (Real.sqrt_pos.mpr hT))
  have h := integral_exp_inner_crossoverConeTransitionTiltedLogOrbit hT k
    (crossoverConeDiagonalState x) a u ha
  dsimp only at h
  rw [crossoverConePrincipalSphericalTest_diagonal,crossoverConePrincipalOrbitalIntegral_eq_hciz x z hx hz] at h
  rw [h,integral_exp_inner_crossoverConeAdditiveGaussianFromSpectrum hT k x a u hb]
  rw [div_eq_mul_inv]
  ring

set_option maxHeartbeats 2400000 in
theorem crossoverConeTransitionTiltedLogOrbit_diagonal_eq_additiveGaussian {T : ℝ} (hT : 0<T)
    (k : ℕ) (x : V[k+1]) (hx : StrictMono x) :
    crossoverConeTransitionTiltedLogOrbit k T (crossoverConeDiagonalState x) =
      ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)/crossoverConeWeylRatio x) •
        crossoverConeAdditiveGaussianFromSpectrum T x := by
  let μ := crossoverConeTransitionTiltedLogOrbit k T (crossoverConeDiagonalState x)
  let γ := crossoverConeAdditiveGaussianFromSpectrum T x
  let c := Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)/crossoverConeWeylRatio x
  let η : Measure E[k+1] := ENNReal.ofReal c • γ
  have hc : 0<c := div_pos (Real.exp_pos _) (crossoverConeWeylRatio_pos x)
  have hηf : IsFiniteMeasure η := by
    constructor
    simp only [η,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top
  have hD := dense_crossoverConeSimpleOrbitalFrequencies (k+1)
  have hI (b : E[k+1]) (hb : b ∈ crossoverConeSimpleOrbitalFrequencies (k+1)) :
      (∫ y, Real.exp ⟪y,b⟫ ∂μ) = ∫ y, Real.exp ⟪y,b⟫ ∂η := by
    obtain ⟨a,u,ha,hRep⟩ := exists_strictMono_ginibreHermitianOrbitalReadout hb
    subst b
    unfold η
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
    exact integral_exp_inner_crossoverConeTransitionTiltedLogOrbit_diagonal hT k x a u hx ha hb
  have hRef (b : E[k+1]) (hb : b ∈ crossoverConeSimpleOrbitalFrequencies (k+1)) :
      0 < ∫ y, Real.exp ⟪y,b⟫ ∂η := by
    obtain ⟨a,u,ha,hRep⟩ := exists_strictMono_ginibreHermitianOrbitalReadout hb
    subst b
    unfold η
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul,
      integral_exp_inner_crossoverConeAdditiveGaussianFromSpectrum hT k x a u hb]
    apply mul_pos hc
    apply mul_pos _ (Real.exp_pos _)
    let z (i : Fin (k+1)) := (Real.sqrt T)⁻¹*a i
    have hz : StrictMono z := fun i j hij ↦ mul_lt_mul_of_pos_left (ha hij) (inv_pos.mpr (Real.sqrt_pos.mpr hT))
    have h := crossoverConePrincipalOrbitalIntegral_eq_hciz x z hx hz
    have hPos : 0 < crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x)
        (fun i ↦ z i-((k:ℝ)/2-i.val)) := by
      let s (i : Fin (k+1)) := z i-((k:ℝ)/2-i.val)
      rw [← crossoverConePrincipalSphericalTest_diagonal]
      exact crossoverConePrincipalSphericalTest_pos s (crossoverConeDiagonalState x)
    rw [h] at hPos
    exact pos_of_mul_pos_right hPos (inv_nonneg.mpr (crossoverConeWeylRatio_pos x).le)
  have hμ : μ ≠ 0 := by
    intro h
    obtain ⟨b,hb⟩ := hD.nonempty
    have hEq := hI b hb
    rw [h,integral_zero_measure] at hEq
    exact (hRef b hb).ne' hEq.symm
  have hη : η ≠ 0 := by
    intro h
    obtain ⟨b,hb⟩ := hD.nonempty
    have hPos := hRef b hb
    rw [h,integral_zero_measure] at hPos
    exact (lt_irrefl _ hPos)
  change μ = η
  refine measure_eq_of_dense_laplace_rays μ η hμ hη hD ?_
  intro b hb t ht
  have hB := smul_mem_crossoverConeSimpleOrbitalFrequencies hb ht
  have hEq := hI (t • b) hB
  have hPos := hRef (t • b) hB
  simp only [real_inner_smul_right] at hEq hPos
  exact ⟨Integrable.of_integral_ne_zero (hEq.trans_ne hPos.ne'),
    Integrable.of_integral_ne_zero hPos.ne',hEq⟩

end NHBandPoisson
