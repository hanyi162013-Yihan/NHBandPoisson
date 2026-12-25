module

public import NHBandPoisson.GinibreDyadicMean
public import NHBandPoisson.GaussianLinearSupportConcentration

/-! The dyadic mean bound and dimension-independent Gaussian
concentration give the exponential estimate for disjoint intervals. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace NNReal

namespace NHBandPoisson

theorem exists_integral_exp_ginibreDisjointCutIntervalSupport_le
    {U V : Type*} [Fintype U] [DecidableEq U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C > (0:ℝ), ∀ {L : ℕ}, 0<L → ∀ {v : ℝ≥0}, 0<v →
      ∀ {S : Matrix (Fin L × U) (Fin L × U) ℝ}, S.PosSemidef →
        ((v:ℝ) • 1-S).PosSemidef →
      ∀ (B : Fin L → V →L[ℝ] EuclideanSpace ℝ U) (j : ℕ),
      let μ := multivariateGaussian (0:EuclideanSpace ℝ (Fin L × U)) S
      let F := ginibreLinearSupport (ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j)
      Integrable F μ ∧ ∀ {t : ℝ}, 0≤t →
        Integrable (fun x ↦ Real.exp (t*F x)) μ ∧
          (∫ x, Real.exp (t*F x) ∂μ)≤
            Real.exp (C*t*j*Real.sqrt ((L:ℝ)*v)+(Real.pi^2/8)*t^2*((L:ℝ)*v)) := by
  obtain ⟨C,hC,hMean⟩ := exists_integral_ginibreDisjointCutIntervalSupport_le (U:=U) (V:=V)
  refine ⟨C,hC,?_⟩
  intro L hL v hv S hS hCov B j μ F
  let E := EuclideanSpace ℝ (Fin L × U)
  let A := ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j
  let R := Real.sqrt (L:ℝ)
  let m := ∫ x, F x ∂μ
  obtain ⟨hI,hM⟩ := hMean hL hv hS hCov B j
  have hA : A.Nonempty := ginibreDisjointIntervalVectors_nonempty B (ginibreCutIntervals L) j
  have hR (a : E) (ha : a∈A) : ‖a‖≤R := by
    simpa only [Fintype.card_fin] using
      norm_le_of_mem_ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j ha
  have hBound (x : E) : F x≤R*‖x‖ := by
    apply csSup_le (hA.image _)
    rintro _ ⟨a,ha,rfl⟩
    rw [mul_comm R]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hR a ha) (norm_nonneg _)))
  have hF : Continuous F :=
    (lipschitzWith_ginibreDisjointIntervalSupport B (ginibreCutIntervals L) j).continuous
  refine ⟨hI,?_⟩
  intro t ht
  have hG : Integrable (fun x : E ↦ Real.exp (t*F x)) μ :=
    (integrable_gaussian_exp_mul_norm (t*R)).mono'
      (Real.continuous_exp.comp (hF.const_mul t)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _),mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBound x) ht))
  have hμ : μ[id]=0 := integral_id_multivariateGaussian'
  have hCenter := integral_exp_centered_gaussian_linearSupport_le hμ
    (show 0≤(v:ℝ)/2 by positivity) (Real.sqrt_nonneg (L:ℝ))
    (integral_exp_multivariateGaussian_dual_le hS hCov) hA hR t
  change (∫ x, Real.exp (t*(F x-m)) ∂μ)≤_ at hCenter
  have hEq (x : E) : Real.exp (t*(F x-m))=Real.exp (-t*m)*Real.exp (t*F x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hEq] at hCenter
  rw [integral_const_mul] at hCenter
  refine ⟨hG,?_⟩
  calc
    _ = Real.exp (t*m)*(Real.exp (-t*m)*(∫ x, Real.exp (t*F x) ∂μ)) := by
      rw [← mul_assoc,← Real.exp_add,show t*m+-t*m=0 by ring,Real.exp_zero,one_mul]
    _ ≤ Real.exp (t*m)*Real.exp ((v:ℝ)/2*(Real.pi/2*t)^2*R^2) :=
      mul_le_mul_of_nonneg_left hCenter (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hM ht
      unfold R
      rw [Real.sq_sqrt (Nat.cast_nonneg L)]
      nlinarith only [h]

end NHBandPoisson
