module

public import NHBandPoisson.CrossoverConeCholeskyQuadraticExpansion
public import NHBandPoisson.CrossoverConeMatrixMeanSquareProduct
public import NHBandPoisson.SquareMomentComparison

/-! The mean difference of Cholesky factors is bounded by the mean
difference of their Gram matrices and a product of second moments. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)

theorem crossoverConeCholeskyFactor_displacement_eq {k : ℕ} (A : M[k])
    (hL : A.IsLowerTriangular) (hD : ∀ i, star (A i i)=A i i) :
    A-1 = crossoverCholeskyTangentFromHermitian k (A*Aᴴ-1) -
      crossoverCholeskyTangentFromHermitian k ((A-1)*(A-1)ᴴ) := by
  let D := A-1
  have hDL : D.IsLowerTriangular := by
    intro i j hij
    change A i j-(1:M[k]) i j=0
    have h : i < j := hij
    rw [hL hij,Matrix.one_apply_ne h.ne,sub_zero]
  have hDD (i : Fin k) : star (D i i)=D i i := by
    simp only [D,Matrix.sub_apply,Matrix.one_apply_eq,star_sub,hD,star_one]
  have hExp : A*Aᴴ-1=D+Dᴴ+D*Dᴴ := by
    have hAA : A=1+D := by unfold D; abel
    conv_lhs => rw [hAA]
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one]
    noncomm_ring
  change D = _
  rw [← crossoverCholeskyTangentFromHermitian_sub,hExp,add_sub_cancel_right,
    crossoverCholeskyTangentFromHermitian_lower_symm D hDL hDD]

theorem frobenius_norm_crossoverCholeskyTangentFromHermitian_le {k : ℕ} (A : M[k]) :
    ‖crossoverCholeskyTangentFromHermitian k A‖ ≤ ‖A‖ := by
  simp_rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.rpow_two]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  unfold crossoverCholeskyTangentFromHermitian
  split_ifs with h₁ h₂
  · exact le_rfl
  · subst j
    rw [norm_div,Complex.norm_ofNat]
    linarith only [norm_nonneg (A i i)]
  · simpa only [norm_zero] using norm_nonneg (A i j)

private def crossoverConeFrobeniusTriangularExtraction (k : ℕ) : E[k] →L[ℝ] E[k] :=
  let F := crossoverConeFrobeniusCoordinates k
  let L : E[k] →ₗ[ℝ] E[k] :=
    { toFun := fun u ↦ F (crossoverCholeskyTangentFromHermitian k (F.symm u))
      map_add' := by
        intro u v
        rw [map_add,crossoverCholeskyTangentFromHermitian_add,map_add]
      map_smul' := by
        intro s u
        rw [RingHom.id_apply,map_smul,crossoverCholeskyTangentFromHermitian_smul,map_smul] }
  L.mkContinuous 1 (fun u ↦ by
    change ‖F (crossoverCholeskyTangentFromHermitian k (F.symm u))‖ ≤ 1*‖u‖
    rw [F.norm_map,one_mul,← F.symm.norm_map u]
    exact frobenius_norm_crossoverCholeskyTangentFromHermitian_le _)

private theorem crossoverConeFrobeniusTriangularExtraction_apply {k : ℕ} (A : M[k]) :
    crossoverConeFrobeniusTriangularExtraction k (crossoverConeFrobeniusCoordinates k A) =
      crossoverConeFrobeniusCoordinates k (crossoverCholeskyTangentFromHermitian k A) := by
  let F := crossoverConeFrobeniusCoordinates k
  change F (crossoverCholeskyTangentFromHermitian k (F.symm (F A))) = _
  rw [F.symm_apply_apply]

private theorem norm_crossoverConeFrobeniusTriangularExtraction_le (k : ℕ) :
    ‖crossoverConeFrobeniusTriangularExtraction k‖ ≤ 1 := by
  apply LinearMap.mkContinuous_norm_le _ zero_le_one
  intro u
  let F := crossoverConeFrobeniusCoordinates k
  change ‖F (crossoverCholeskyTangentFromHermitian k (F.symm u))‖ ≤ 1*‖u‖
  rw [F.norm_map,one_mul,← F.symm.norm_map u]
  exact frobenius_norm_crossoverCholeskyTangentFromHermitian_le _

set_option maxHeartbeats 2900000 in
theorem norm_integral_crossoverConeFactor_difference_le_of_gram_mean {k : ℕ}
    (ν : ProbabilityMeasure Z[k])
    (hL : ∀ᵐ q ∂(ν : Measure Z[k]), q.1.IsLowerTriangular ∧ q.2.IsLowerTriangular)
    (hD : ∀ᵐ q ∂(ν : Measure Z[k]), (∀ i, star (q.1 i i)=q.1 i i) ∧ (∀ i, star (q.2 i i)=q.2 i i))
    (hX : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-1)) 2 (ν : Measure Z[k]))
    (hY : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.2-1)) 2 (ν : Measure Z[k]))
    (hG : Integrable (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1*q.1ᴴ-q.2*q.2ᴴ))
      (ν : Measure Z[k])) :
    ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1-q.2) ∂(ν : Measure Z[k])‖ ≤
      ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1*q.1ᴴ-q.2*q.2ᴴ) ∂(ν : Measure Z[k])‖ +
      (Real.sqrt (∫ q : Z[k], ‖q.1-1‖^2 ∂(ν : Measure Z[k])) +
       Real.sqrt (∫ q : Z[k], ‖q.2-1‖^2 ∂(ν : Measure Z[k]))) *
        Real.sqrt (∫ q : Z[k], ‖q.1-q.2‖^2 ∂(ν : Measure Z[k])) := by
  let F := crossoverConeFrobeniusCoordinates k
  let μ := (ν : Measure Z[k])
  let T := crossoverConeFrobeniusTriangularExtraction k
  let X (q : Z[k]) := q.1-1
  let Y (q : Z[k]) := q.2-1
  let V (q : Z[k]) := q.1-q.2
  let G (q : Z[k]) := q.1*q.1ᴴ-q.2*q.2ᴴ
  let Q (q : Z[k]) := X q*(X q)ᴴ-Y q*(Y q)ᴴ
  have hV (q : Z[k]) : V q = X q-Y q := by unfold V X Y; abel
  have hVlp : MemLp (fun q ↦ F (V q)) 2 μ := by
    have h : MemLp (fun q ↦ F (X q)-F (Y q)) 2 μ := hX.sub hY
    exact (memLp_congr_ae (ae_of_all μ fun q ↦ by rw [hV,map_sub])).mpr h
  have hXL : MemLp (fun q ↦ ‖X q‖) 2 μ := by
    simpa only [LinearIsometryEquiv.norm_map] using hX.norm
  have hYL : MemLp (fun q ↦ ‖Y q‖) 2 μ := by
    simpa only [LinearIsometryEquiv.norm_map] using hY.norm
  have hVL : MemLp (fun q ↦ ‖V q‖) 2 μ := by
    simpa only [LinearIsometryEquiv.norm_map] using hVlp.norm
  have hQpt (q : Z[k]) : ‖F (Q q)‖ ≤ ‖X q‖*‖V q‖ + ‖Y q‖*‖V q‖ := by
    rw [F.norm_map]
    have hE : Q q = X q*(V q)ᴴ+V q*(Y q)ᴴ := by
      rw [hV,Matrix.conjTranspose_sub]
      unfold Q
      noncomm_ring
    rw [hE]
    refine (norm_add_le _ _).trans ?_
    have h₁ := frobenius_norm_mul (X q) (V q)ᴴ
    have h₂ := frobenius_norm_mul (V q) (Y q)ᴴ
    rw [frobenius_norm_conjTranspose] at h₁ h₂
    rw [mul_comm ‖Y q‖]
    exact add_le_add h₁ h₂
  have hQm : AEStronglyMeasurable (fun q ↦ F (Q q)) μ := by
    have hB : @BorelSpace M[k]
        ((inferInstance : PseudoMetricSpace M[k]).toUniformSpace.toTopologicalSpace) inferInstance :=
      inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
    have hO : @OpensMeasurableSpace M[k]
        ((inferInstance : PseudoMetricSpace M[k]).toUniformSpace.toTopologicalSpace) inferInstance :=
      ⟨hB.measurable_eq.ge⟩
    have hF : Measurable F := F.continuous.measurable
    have hQQ : Measurable Q := by
      apply Measurable.of_eval_matrix
      intro i j
      unfold Q X Y
      simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
      fun_prop
    exact (hF.comp hQQ).aestronglyMeasurable
  have hXVI : Integrable (fun q ↦ ‖X q‖*‖V q‖) μ := hXL.integrable_mul hVL
  have hYVI : Integrable (fun q ↦ ‖Y q‖*‖V q‖) μ := hYL.integrable_mul hVL
  have hQI : Integrable (fun q ↦ F (Q q)) μ :=
    (hXVI.add hYVI).mono' hQm (ae_of_all _ hQpt)
  have hId : (fun q ↦ F (V q)) =ᵐ[μ] (fun q ↦ T (F (G q)) - T (F (Q q))) := by
    filter_upwards [hL,hD] with q hLq hDq
    rw [show T (F (G q)) = F (crossoverCholeskyTangentFromHermitian k (G q)) from
      crossoverConeFrobeniusTriangularExtraction_apply _,
      show T (F (Q q)) = F (crossoverCholeskyTangentFromHermitian k (Q q)) from
      crossoverConeFrobeniusTriangularExtraction_apply _, ← map_sub]
    apply congrArg F
    obtain h₁ := crossoverConeCholeskyFactor_displacement_eq q.1 hLq.1 hDq.1
    obtain h₂ := crossoverConeCholeskyFactor_displacement_eq q.2 hLq.2 hDq.2
    rw [hV,show X q = q.1-1 from rfl,show Y q = q.2-1 from rfl]
    conv_lhs => rw [h₁,h₂]
    unfold G Q X Y
    have hE : q.1*q.1ᴴ-q.2*q.2ᴴ=(q.1*q.1ᴴ-1)-(q.2*q.2ᴴ-1) := by abel
    rw [hE]
    simp_rw [crossoverCholeskyTangentFromHermitian_sub]
    abel
  have hTG := T.integral_comp_comm hG
  have hTQ := T.integral_comp_comm hQI
  have hG' : Integrable (fun q ↦ T (F (G q))) μ := T.integrable_comp hG
  have hQ' : Integrable (fun q ↦ T (F (Q q))) μ := T.integrable_comp hQI
  have hT : ‖T‖ ≤ 1 := norm_crossoverConeFrobeniusTriangularExtraction_le k
  change ‖∫ q, F (V q) ∂μ‖ ≤ ‖∫ q, F (G q) ∂μ‖ +
    (Real.sqrt (∫ q, ‖X q‖^2 ∂μ) + Real.sqrt (∫ q, ‖Y q‖^2 ∂μ)) *
      Real.sqrt (∫ q, ‖V q‖^2 ∂μ)
  rw [integral_congr_ae hId,integral_sub hG' hQ',hTG,hTQ]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (T.le_opNorm _).trans ?_
    have h := mul_le_mul_of_nonneg_right hT (norm_nonneg (∫ q, F (G q) ∂μ))
    rwa [one_mul] at h
  · apply (T.le_opNorm _).trans
    rw [← one_mul ((Real.sqrt (∫ q, ‖X q‖^2 ∂μ) + Real.sqrt (∫ q, ‖Y q‖^2 ∂μ)) *
      Real.sqrt (∫ q, ‖V q‖^2 ∂μ))]
    apply mul_le_mul hT _ (norm_nonneg _) zero_le_one
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hQI.norm (hXVI.add hYVI) hQpt).trans ?_
    change (∫ q, ‖X q‖*‖V q‖ + ‖Y q‖*‖V q‖ ∂μ) ≤ _
    rw [integral_add hXVI hYVI,add_mul]
    have hNX (q : Z[k]) : ‖‖X q‖‖ = ‖X q‖ := Real.norm_of_nonneg (norm_nonneg _)
    have hNY (q : Z[k]) : ‖‖Y q‖‖ = ‖Y q‖ := Real.norm_of_nonneg (norm_nonneg _)
    have hNV (q : Z[k]) : ‖‖V q‖‖ = ‖V q‖ := Real.norm_of_nonneg (norm_nonneg _)
    exact add_le_add
      (by simpa only [hNX,hNV] using integral_mul_norm_le_sqrt_integral_sq hXL hVL)
      (by simpa only [hNY,hNV] using integral_mul_norm_le_sqrt_integral_sq hYL hVL)

end NHBandPoisson
