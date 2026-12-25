module

public import NHBandPoisson.CrossoverConeScaledFactorExpansion
public import NHBandPoisson.CrossoverConeIsotropicGaussianTangent
public import NHBandPoisson.CrossoverCompactDiagonalCommutatorMoment

/-! The expected quadratic diagonal coefficient of the isotropic
factor agrees with the free Cholesky diagonal drift. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => Fin k × Fin k → ℝ
local notation "γ[" k "]" => crossoverCompactHermitianGaussian k 1

theorem integrable_and_integral_normSq_crossoverConeGaussian_entry (k : ℕ) (i j : Fin k) :
    Integrable (fun H : M[k] ↦ ‖H i j‖^2) (γ[k]) ∧
      (∫ H : M[k], ‖H i j‖^2 ∂γ[k]) = 1 := by
  let F := crossoverCompactFrobeniusCoordinates k
  let f (H : M[k]) := ‖H i j‖^2
  have hF : Measurable F := F.continuous.measurable
  have hf : Continuous f := (continuous_id.matrix_elem i j).norm.pow 2
  have h := integrable_and_integral_normSq_crossoverCompactGaussian_entry k 1 i j
  unfold crossoverCompactHermitianGaussian
  change Integrable f _ ∧ (∫ H, f H ∂_) = 1
  rw [integrable_map_measure hf.aestronglyMeasurable hF.aemeasurable,
    integral_map hF.aemeasurable hf.aestronglyMeasurable]
  exact h

theorem integrable_and_integral_crossoverConeGaussian_square_diagonal (k : ℕ) (i : Fin k) :
    Integrable (fun H : M[k] ↦ ((H*H) i i).re) (γ[k]) ∧
      (∫ H : M[k], ((H*H) i i).re ∂γ[k]) = (k:ℝ) := by
  have hE : (fun H : M[k] ↦ ((H*H) i i).re) =ᵐ[γ[k]]
      (fun H ↦ ∑ j, ‖H i j‖^2) := by
    filter_upwards [ae_crossoverCompactHermitianGaussian_hermitian k] with H hH
    rw [Matrix.mul_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : star (H i j)=H j i := congrArg (fun P : M[k] ↦ P j i) hH.eq
    rw [← h,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hI (j : Fin k) := (integrable_and_integral_normSq_crossoverConeGaussian_entry k i j).1
  have hM (j : Fin k) := (integrable_and_integral_normSq_crossoverConeGaussian_entry k i j).2
  refine ⟨(integrable_finsetSum _ (fun j _ ↦ hI j)).congr hE.symm,?_⟩
  rw [integral_congr_ae hE,integral_finsetSum _ (fun j _ ↦ hI j)]
  simp only [hM,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

private theorem normSq_crossoverConeGaussianLower_entry {k : ℕ} (H : M[k]) (i j : Fin k) :
    ‖crossoverCholeskyTangentFromHermitian k H i j‖^2 =
      if j < i then ‖H i j‖^2 else if i=j then ‖H i i‖^2/4 else 0 := by
  unfold crossoverCholeskyTangentFromHermitian
  split_ifs
  · rfl
  · rw [norm_div,Complex.norm_ofNat,div_pow]
    norm_num
  · simp

set_option maxHeartbeats 1900000 in
theorem integrable_and_integral_crossoverConeGaussian_lower_gram_diagonal (k : ℕ) (i : Fin k) :
    let T := crossoverCholeskyTangentFromHermitian k
    Integrable (fun H : M[k] ↦ ((T H*(T H)ᴴ) i i).re) (γ[k]) ∧
      (∫ H : M[k], ((T H*(T H)ᴴ) i i).re ∂γ[k]) = (i.val:ℝ)+1/4 := by
  intro T
  let _ : IsProbabilityMeasure γ[k] := isProbabilityMeasure_crossoverCompactHermitianGaussian k
  let F (j : Fin k) (H : M[k]) :=
    if j < i then ‖H i j‖^2 else if i=j then ‖H i i‖^2/4 else 0
  have hEq (H : M[k]) : ((T H*(T H)ᴴ) i i).re = ∑ j, F j H := by
    rw [Matrix.mul_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact normSq_crossoverConeGaussianLower_entry H i j
  have hI (j : Fin k) : Integrable (F j) (γ[k]) := by
    by_cases hji : j < i
    · simpa only [F,hji,ite_true] using
        (integrable_and_integral_normSq_crossoverConeGaussian_entry k i j).1
    · by_cases heq : i=j
      · subst j
        simpa only [F,lt_irrefl,ite_true,ite_false] using
          ((integrable_and_integral_normSq_crossoverConeGaussian_entry k i i).1.div_const 4)
      · simpa only [F,hji,heq,ite_false] using (integrable_const (μ := γ[k]) (0:ℝ))
  have hM (j : Fin k) : (∫ H, F j H ∂γ[k]) = (if j < i then 1 else 0)+(if j=i then 1/4 else 0) := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp only [F,hj,ite_true,(integrable_and_integral_normSq_crossoverConeGaussian_entry k i j).2,
        hj.ne,ite_false,add_zero]
    · simp only [F,lt_irrefl,ite_false,ite_true,zero_add,integral_div,
        (integrable_and_integral_normSq_crossoverConeGaussian_entry k j j).2]
    · simp only [F,hj.not_gt,hj.ne,hj.ne',ite_false,integral_zero,add_zero]
  refine ⟨(integrable_finsetSum _ (fun j _ ↦ hI j)).congr (ae_of_all _ fun H ↦ (hEq H).symm),?_⟩
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun j _ ↦ hI j)]
  simp_rw [hM]
  rw [Finset.sum_add_distrib]
  have hS : Finset.univ.filter (fun j : Fin k ↦ j < i) = Finset.Iio i := by ext j; simp
  rw [← Finset.sum_filter,hS,Finset.sum_const,Fin.card_Iio,nsmul_eq_mul,mul_one]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem integral_crossoverConeIsotropicGaussianFactor_quadratic_diagonal (k : ℕ) (i : Fin k) :
    let T := crossoverCholeskyTangentFromHermitian k
    let K (H : M[k]) := ((1/4:ℝ) • (H*H)+((k:ℝ)/4) • (1:M[k]))
    (∫ H : M[k], ((T (K H)-T (T H*(T H)ᴴ)) i i).re ∂γ[k]) =
      (k:ℝ)/4-(i.val:ℝ)/2-1/8 := by
  intro T K
  have hProb := isProbabilityMeasure_crossoverCompactHermitianGaussian k
  have hS := integrable_and_integral_crossoverConeGaussian_square_diagonal k i
  have hU := integrable_and_integral_crossoverConeGaussian_lower_gram_diagonal k i
  have hT (X : M[k]) : (T X i i).re = (X i i).re/2 := by
    change (crossoverCholeskyTangentFromHermitian k X i i).re = _
    simp only [crossoverCholeskyTangentFromHermitian,lt_irrefl,ite_false,ite_true]
    norm_num [Complex.div_re,Complex.normSq]
  have hPoint (H : M[k]) : ((T (K H)-T (T H*(T H)ᴴ)) i i).re =
      (1/8:ℝ)*((H*H) i i).re+(k:ℝ)/8-(1/2:ℝ)*((T H*(T H)ᴴ) i i).re := by
    rw [Matrix.sub_apply,Complex.sub_re,hT,hT]
    unfold K
    simp only [Matrix.add_apply,Complex.add_re,Matrix.smul_apply,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Matrix.one_apply_eq,zero_mul,sub_zero,mul_one]
    ring
  have h₁ : Integrable (fun H : M[k] ↦ (1/8:ℝ)*((H*H) i i).re) (γ[k]) := hS.1.const_mul _
  have h₂ : Integrable (fun H : M[k] ↦ (1/2:ℝ)*((T H*(T H)ᴴ) i i).re) (γ[k]) := hU.1.const_mul _
  have h₃ : Integrable (fun _ : M[k] ↦ (k:ℝ)/8) (γ[k]) := integrable_const _
  have h₄ : Integrable (fun H : M[k] ↦ (1/8:ℝ)*((H*H) i i).re+(k:ℝ)/8) (γ[k]) := h₁.add h₃
  simp_rw [hPoint]
  rw [integral_sub h₄ h₂,integral_add h₁ h₃,integral_const_mul,integral_const_mul,hS.2,hU.2]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul]
  ring

theorem integral_crossoverFreeCholeskyTerminalLaw_diagonal_exp {t : ℝ} (ht : 0 < t)
    (k : ℕ) (i : Fin (k+1)) :
    let v (j : ℕ) := ((k:ℝ)-2*j)/4
    (∫ A : M[k+1], (A i i).re ∂(crossoverFreeCholeskyTerminalLaw ht v k : Measure M[k+1])) =
      Real.exp (t*(((k+1:ℕ):ℝ)/4-(i.val:ℝ)/2-1/8)) := by
  intro v
  let E := EuclideanSpace ℝ (GinibreHermitianComponent (k+1))
  let μ := (crossoverFreeWeylEulerCoordinateLaw t k : Measure E)
  let F (u : E) := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  let D (u : E) := u (Sum.inl i)
  let f (r : ℝ) := Real.exp ((1/2:ℝ)*r)
  have hF : Measurable F := continuous_ginibreFrameTriangular_allRanks.measurable.comp
    (measurable_ginibreHermitianTangentOfComponents.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : GinibreHermitianComponent (k+1) ↦ ℝ)).continuous.measurable)
  have hD : Measurable D := (EuclideanSpace.proj (Sum.inl i)).continuous.measurable
  have hf : Continuous f := Real.continuous_exp.comp (continuous_id.const_mul _)
  have hM := congrArg (fun m : ProbabilityMeasure M[k+1] ↦ (m : Measure M[k+1]))
    (crossoverFreeWeylEulerCoordinateLaw_map_increment ht k)
  change μ.map F = (crossoverFreeCholeskyTerminalLaw ht v k : Measure M[k+1]) at hM
  have hP (u : E) : (F u i i).re = f (D u) := by
    unfold F crossoverCholeskyGaussianIncrement
    rw [ginibreFrameTriangular_diag,Complex.ofReal_re]
    change Real.exp ((D u)/2)=f (D u)
    unfold f
    congr 1
    ring
  have hEval : Continuous (fun A : M[k+1] ↦ (A i i).re) :=
    Complex.continuous_re.comp (continuous_id.matrix_elem i i)
  rw [← hM,integral_map hF.aemeasurable hEval.aestronglyMeasurable]
  simp_rw [hP]
  rw [← integral_map hD.aemeasurable hf.aestronglyMeasurable,
    map_crossoverFreeWeylEulerCoordinateLaw_diagonal ht]
  have hGauss := congrFun (mgf_fun_id_gaussianReal
    (μ := t*crossoverCholeskyEulerDrift (k+1) (Sum.inl i)) (v := t.toNNReal)) (1/2:ℝ)
  change (∫ x, f x ∂gaussianReal (t*crossoverCholeskyEulerDrift (k+1) (Sum.inl i)) t.toNNReal) = _ at hGauss
  rw [hGauss,Real.coe_toNNReal _ ht.le]
  congr 1
  unfold crossoverCholeskyEulerDrift crossoverCholeskyFlowDivergence ginibreWeylFrequencyCenter
  simp only [Nat.cast_add,Nat.cast_one]
  ring

end NHBandPoisson
