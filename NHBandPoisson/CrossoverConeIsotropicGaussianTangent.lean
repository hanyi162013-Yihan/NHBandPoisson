module

public import NHBandPoisson.CrossoverConeIsotropicGaussianStep

/-! The normalized isotropic step converges to the standard
Hermitian Gaussian law as the step size approaches zero. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem ae_crossoverCompactHermitianGaussian_hermitian (k : ℕ) :
    ∀ᵐ H ∂crossoverCompactHermitianGaussian k 1, H.IsHermitian := by
  let C := crossoverCompactFrobeniusCoordinates k
  have hC : Measurable C := C.continuous.measurable
  have hS : MeasurableSet {H : M[k] | H.IsHermitian} :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet
  unfold crossoverCompactHermitianGaussian
  rw [ae_map_iff hC.aemeasurable hS]
  exact ae_of_all _ isHermitian_crossoverCompactFrobeniusCoordinates

private def crossoverConeIsotropicSecant {k : ℕ} (p : ℝ × M[k]) : M[k] :=
  p.2 + ((Real.sqrt p.1/4:ℝ):ℂ) • (p.2*p.2) + ((((k:ℝ)*Real.sqrt p.1/4):ℝ):ℂ) • (1 : M[k])

private theorem continuous_crossoverConeIsotropicSecant (k : ℕ) :
    Continuous (crossoverConeIsotropicSecant (k := k)) := by
  let Z := crossoverConeIsotropicSecant (k := k)
  have hS : Continuous (fun p : ℝ × M[k] ↦ Real.sqrt p.1) := Real.continuous_sqrt.comp continuous_fst
  have hD : Continuous (fun p : ℝ × M[k] ↦ ((Real.sqrt p.1/4:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (hS.div_const 4)
  have hE : Continuous (fun p : ℝ × M[k] ↦ ((((k:ℝ)*Real.sqrt p.1/4):ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp ((hS.const_mul (k:ℝ)).div_const 4)
  change Continuous Z
  apply continuous_matrix
  intro i j
  simp only [Z,crossoverConeIsotropicSecant,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((continuous_snd.matrix_elem i j).add
    (hD.mul ((continuous_snd.matrix_mul continuous_snd).matrix_elem i j))).add
    (hE.mul continuous_const)

private theorem crossoverConeIsotropicSecant_eq {k : ℕ} {t : ℝ} (ht : 0 < t)
    (H : M[k]) (hH : H.IsHermitian) :
    crossoverConeIsotropicSecant (t,H) = (Real.sqrt t : ℂ)⁻¹ • (crossoverConeIsotropicGaussianStep t H-1) := by
  let s : ℂ := (Real.sqrt t : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hS : s^2 = (t:ℂ) := by unfold s; rw [← Complex.ofReal_pow,Real.sq_sqrt ht.le]
  have hA : ((t/4:ℝ):ℂ) = s^2/4 := by rw [hS]; push_cast; rfl
  have hB : ((((k:ℝ)*t/4):ℝ):ℂ) = (k:ℂ)*s^2/4 := by rw [hS]; push_cast; rfl
  have hK : s⁻¹*(s^2/4) = s/4 := by field_simp [hs]
  have hL : s⁻¹*((k:ℂ)*s^2/4) = (k:ℂ)*s/4 := by field_simp [hs]
  rw [crossoverConeIsotropicGaussianStep_eq_quadratic ht.le H hH]
  change _ = s⁻¹ • (1+s • H+((t/4:ℝ):ℂ) • (H*H)+((((k:ℝ)*t/4):ℝ):ℂ) • (1:M[k])-1)
  rw [show 1+s • H+((t/4:ℝ):ℂ) • (H*H)+((((k:ℝ)*t/4):ℝ):ℂ) • (1:M[k])-1 =
    s • H+((t/4:ℝ):ℂ) • (H*H)+((((k:ℝ)*t/4):ℝ):ℂ) • (1:M[k]) by abel,
    smul_add,smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ hs,one_smul,hA,hB,hK,hL]
  unfold crossoverConeIsotropicSecant s
  push_cast
  rfl

set_option maxHeartbeats 1800000 in
theorem tendsto_crossoverConeIsotropicGaussianStepLaw_normalized (k : ℕ) :
    Tendsto (fun t : Set.Ioi (0:ℝ) ↦ (crossoverConeIsotropicGaussianStepLaw k t).map
      (fun Q : M[k] ↦ (Real.sqrt (t:ℝ):ℂ)⁻¹ • (Q-1)))
      (comap Subtype.val (𝓝 (0:ℝ)))
      (𝓝 (⟨crossoverCompactHermitianGaussian k 1,isProbabilityMeasure_crossoverCompactHermitianGaussian k⟩ :
        ProbabilityMeasure M[k])) := by
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  let : TopologicalSpace.PseudoMetrizableSpace M[k] :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin k → ℂ))
  let : SecondCountableTopology M[k] :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  let μ : ProbabilityMeasure M[k] :=
    ⟨crossoverCompactHermitianGaussian k 1,isProbabilityMeasure_crossoverCompactHermitianGaussian k⟩
  let ν (t : ℝ) := μ.map (fun H ↦ crossoverConeIsotropicSecant (t,H))
  have hν : Continuous ν := (continuous_probabilityMeasure_map_family (continuous_crossoverConeIsotropicSecant k)).comp
    (continuous_id.prodMk continuous_const)
  have hZero : ν 0 = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ:Measure M[k]).map (fun H ↦ crossoverConeIsotropicSecant (0,H)) = μ
    simp [crossoverConeIsotropicSecant,Measure.map_id']
  change Tendsto _ _ (𝓝 μ)
  rw [← hZero]
  refine (hν.tendsto 0 |>.comp tendsto_comap).congr fun t ↦ ?_
  let F (Q : M[k]) := (Real.sqrt (t:ℝ):ℂ)⁻¹ • (Q-1)
  have hF : Measurable F := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun Q : M[k] ↦ (Real.sqrt (t:ℝ):ℂ)⁻¹ * (Q i j-(1:M[k]) i j))
    exact ((measurable_id.eval_matrix).sub measurable_const).const_mul _
  have hS := (continuous_crossoverConeIsotropicGaussianStep k t).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (μ:Measure M[k]).map (fun H ↦ crossoverConeIsotropicSecant (t,H)) =
    (((μ:Measure M[k]).map (crossoverConeIsotropicGaussianStep t)).map F)
  rw [Measure.map_map hF hS]
  apply Measure.map_congr
  filter_upwards [ae_crossoverCompactHermitianGaussian_hermitian k] with H hH
  exact crossoverConeIsotropicSecant_eq t.property H hH

end NHBandPoisson
