module

public import NHBandPoisson.PhaseUnitary
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Orthogonally compressed dilation on the polynomial subspace of the
one-coordinate phase Hilbert space. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

noncomputable def phaseDilationCoefficients (D : ℕ) (t : ℂ) :
    (Fin (D+1) → ℂ) →ₗ[ℂ] (Fin (D+1) → ℂ) where
  toFun p k := t^k.val*p k
  map_add' p q := by ext k; exact mul_add _ _ _
  map_smul' c p := by
    ext k
    change t^k.val*(c*p k)=c*(t^k.val*p k)
    ring

theorem vectorPolynomialEval_phaseDilationCoefficients {D : ℕ}
    (t : ℂ) (p : Fin (D+1) → ℂ) (z : ℂ) :
    vectorPolynomialEval (phaseDilationCoefficients D t p) z=vectorPolynomialEval p (t*z) := by
  unfold vectorPolynomialEval
  apply Finset.sum_congr rfl
  intro k _
  change z^k.val*(t^k.val*p k)=(t*z)^k.val*p k
  rw [mul_pow]
  ring

noncomputable def phasePolynomialRange (D : ℕ) (a : ℝ) :=
  LinearMap.range (phasePolynomialToLp D a)

noncomputable instance instPhasePolynomialRangeFiniteDimensional (D : ℕ) (a : ℝ) :
    FiniteDimensional ℂ (phasePolynomialRange D a) :=
  LinearMap.finiteDimensional_range _

noncomputable def phasePolynomialEquiv (D : ℕ) {a : ℝ} (ha : 0≤a) :
    (Fin (D+1) → ℂ) ≃ₗ[ℂ] phasePolynomialRange D a :=
  LinearEquiv.ofInjective _ (phasePolynomialToLp_injective ha D)

noncomputable def phaseDilationOnRange (D : ℕ) {a : ℝ} (ha : 0≤a) (t : ℂ) :
    phasePolynomialRange D a →L[ℂ] Lp ℂ 2 (phaseAngleLaw a) :=
  LinearMap.toContinuousLinearMap
    ((phasePolynomialToLp D a).comp
      ((phaseDilationCoefficients D t).comp (phasePolynomialEquiv D ha).symm.toLinearMap))

noncomputable def phaseDilationOperator (D : ℕ) {a : ℝ} (ha : 0≤a) (t : ℂ) :
    Lp ℂ 2 (phaseAngleLaw a) →L[ℂ] Lp ℂ 2 (phaseAngleLaw a) :=
  (phaseDilationOnRange D ha t).comp (phasePolynomialRange D a).orthogonalProjectionOnto

theorem phaseDilationOperator_phasePolynomialToLp (D : ℕ) {a : ℝ} (ha : 0≤a) (t : ℂ)
    (p : Fin (D+1) → ℂ) :
    phaseDilationOperator D ha t (phasePolynomialToLp D a p)=
      phasePolynomialToLp D a (phaseDilationCoefficients D t p) := by
  let Q := phasePolynomialEquiv D ha
  have hp : (Q p : Lp ℂ 2 (phaseAngleLaw a))=phasePolynomialToLp D a p := rfl
  rw [← hp]
  unfold phaseDilationOperator
  rw [ContinuousLinearMap.comp_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  change phasePolynomialToLp D a (phaseDilationCoefficients D t (Q.symm (Q p)))=_
  rw [LinearEquiv.symm_apply_apply]

noncomputable def phaseDilationSquareBound (D : ℕ) (a : ℝ) : ℝ :=
  ((phaseInterpolationConstant D)^2*(2*Real.pi*Real.exp 1))*(1+a)^(2*D+1)

theorem phaseDilationSquareBound_nonneg (D : ℕ) {a : ℝ} (ha : 0≤a) :
    0≤phaseDilationSquareBound D a := by
  unfold phaseDilationSquareBound
  positivity

theorem sq_norm_phaseDilationPolynomial_le (D : ℕ) {a : ℝ} (ha : 0≤a)
    {t : ℂ} (ht : ‖t‖≤2) (p : Fin (D+1) → ℂ) :
    ‖phasePolynomialToLp D a (phaseDilationCoefficients D t p)‖^2≤
      phaseDilationSquareBound D a*‖phasePolynomialToLp D a p‖^2 := by
  let C := phaseDilationSquareBound D a*‖phasePolynomialToLp D a p‖^2
  letI := isProbabilityMeasure_phaseAngleLaw a
  have hEval (x : ℝ) :
      ‖phasePolynomialFun (phaseDilationCoefficients D t p) x‖^2≤C := by
    unfold phasePolynomialFun
    rw [vectorPolynomialEval_phaseDilationCoefficients]
    have hz : ‖t*phaseAtAngle x‖≤2 := by rw [norm_mul,norm_phaseAtAngle,mul_one]; exact ht
    have h := sq_norm_vectorPolynomialEval_le_phaseAngleLaw p ha _ hz
    change ‖vectorPolynomialEval p (t*phaseAtAngle x)‖^2≤
      phaseDilationSquareBound D a*(∫ y, ‖phasePolynomialFun p y‖^2 ∂phaseAngleLaw a) at h
    rwa [← sq_norm_phasePolynomialToLp D a p] at h
  rw [sq_norm_phasePolynomialToLp]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun x ↦ sq_nonneg _))
    (integrable_const C) (ae_of_all _ hEval)).trans_eq ?_
  simp only [integral_const,probReal_univ,one_smul,C]

theorem norm_phaseDilationOperator_le (D : ℕ) {a : ℝ} (ha : 0≤a) {t : ℂ} (ht : ‖t‖≤2) :
    ‖phaseDilationOperator D ha t‖≤Real.sqrt (phaseDilationSquareBound D a) := by
  let C := phaseDilationSquareBound D a
  let Q := phasePolynomialEquiv D ha
  have hC : 0≤C := phaseDilationSquareBound_nonneg D ha
  have hRange : ‖phaseDilationOnRange D ha t‖≤Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    obtain ⟨p,rfl⟩ := Q.surjective x
    change ‖phasePolynomialToLp D a (phaseDilationCoefficients D t (Q.symm (Q p)))‖≤
      Real.sqrt C*‖phasePolynomialToLp D a p‖
    rw [LinearEquiv.symm_apply_apply]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC]
    exact sq_norm_phaseDilationPolynomial_le D ha ht p
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hRange (Submodule.orthogonalProjectionOnto_norm_le _)
      (norm_nonneg ((phasePolynomialRange D a).orthogonalProjectionOnto))
      (Real.sqrt_nonneg _)).trans_eq (mul_one _))

end NHBandPoisson
