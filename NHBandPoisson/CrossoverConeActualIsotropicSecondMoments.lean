module

public import NHBandPoisson.CrossoverConeCoupledFactorSecondMoments

/-! The normalized Gaussian coupling yields small-time factor second
moments for the actual and isotropic laws. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Matrix.Norms.Frobenius Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

/-- The second moment of the coupled factor difference. -/
@[expose] def crossoverConeFactorCouplingSquareError {k : ℕ} (ν : ProbabilityMeasure Z[k]) : ℝ :=
  ∫ p : Z[k], ‖p.1-p.2‖^2 ∂(ν : Measure Z[k])

private theorem measurableSet_crossoverConeLowerRealDiag (k : ℕ) :
    MeasurableSet {A : M[k] | A.IsLowerTriangular ∧ ∀ i, star (A i i)=A i i} := by
  have hL : MeasurableSet {A : M[k] | A.IsLowerTriangular} := by
    change MeasurableSet {A : M[k] | ∀ i j, i<j → A i j=0}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun
        (measurable_id.eval_matrix (i := i) (j := j)) measurable_const
  have hD : MeasurableSet {A : M[k] | ∀ i, star (A i i)=A i i} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ ?_
    have h := (measurable_id : Measurable (id : M[k] → M[k])).eval_matrix (i := i) (j := i)
    exact measurableSet_eq_fun ((continuous_star.measurable (α := ℂ)).comp h) h
  exact hL.inter hD

set_option maxHeartbeats 4000000 in
theorem exists_crossoverConeActualIsotropicFactorCoupling_second_moments (k : ℕ) :
    ∃ r > 0, ∃ ν : ℝ → ProbabilityMeasure Z[k+1], ∃ C ≥ 0,
      (∀ {t : ℝ}, 0 < t → (ν t).map Prod.fst = crossoverFreeWeylClippedFactorLaw k t r) ∧
      (∀ {t : ℝ} (ht : 0 < t), (ν t).map Prod.snd = crossoverConeIsotropicGaussianFactorLaw k ht) ∧
      (∀ {t : ℝ}, 0 < t → ∀ᵐ p ∂(ν t : Measure Z[k+1]),
        (p.1.IsLowerTriangular ∧ ∀ i, star (p.1 i i)=p.1 i i) ∧
        (p.2.IsLowerTriangular ∧ ∀ i, star (p.2 i i)=p.2 i i)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), CrossoverConeFactorDisplacementSecondMoments (ν t) (C*t) (C*t)
        (crossoverConeFactorCouplingSquareError (ν t))) ∧
      Tendsto (fun t ↦ crossoverConeFactorCouplingSquareError (ν t)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨r,hr,ρ,hρ,A,hA,hM⟩ := exists_crossoverConeCoupledEulerFactorReadout_secondMoment_bounds k
  obtain ⟨π,hF,hS,_,hDiff⟩ := exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_gaussian_coupling k
  let μ (t : ℝ) := crossoverFreeWeylNormalizedEulerCoordinateLaw t k
  let γ := crossoverConeStandardEulerGaussian (k+1)
  have hγ : MemLp (id : E[k+1] → E[k+1]) 4 (γ : Measure E[k+1]) := by
    change MemLp id 4 (stdGaussian E[k+1])
    exact IsGaussian.memLp_id _ _ (by norm_num)
  let D := ∫ u : E[k+1], ‖u‖^4 ∂(γ : Measure E[k+1])
  have hD₀ : 0 ≤ D := integral_nonneg fun _ ↦ by positivity
  obtain ⟨B,hB⟩ := exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_fourth_le k
  have hB₀ : 0 ≤ B := (integral_nonneg (fun _ ↦ by positivity)).trans
    (hB (by norm_num : (0:ℝ) < 1) le_rfl).2
  let S := 1+B+D
  have hS₀ : 0 ≤ S := by unfold S; positivity
  let ν (t : ℝ) : ProbabilityMeasure Z[k+1] :=
    if ht : 0 < t then (π t).map (crossoverConeCoupledEulerFactorReadout k r ht) else diracProba 1
  let C := (8+A)*S
  have hMargL {t : ℝ} (ht : 0 < t) : (ν t).map Prod.fst = crossoverFreeWeylClippedFactorLaw k t r := by
    simpa only [ν,dite_eq_left ht] using map_crossoverConeCoupledEulerFactorReadout_fst k r ht (π t) (hF t)
  have hMargR {t : ℝ} (ht : 0 < t) : (ν t).map Prod.snd = crossoverConeIsotropicGaussianFactorLaw k ht := by
    simpa only [ν,dite_eq_left ht] using map_crossoverConeCoupledEulerFactorReadout_snd k r ht (π t) (hS t)
  have hShape {t : ℝ} (ht : 0 < t) : ∀ᵐ p ∂(ν t : Measure Z[k+1]),
      (p.1.IsLowerTriangular ∧ ∀ i, star (p.1 i i)=p.1 i i) ∧
      (p.2.IsLowerTriangular ∧ ∀ i, star (p.2 i i)=p.2 i i) := by
    have hm := measurableSet_crossoverConeLowerRealDiag (k+1)
    have hm' : MeasurableSet {p : Z[k+1] |
        (p.1.IsLowerTriangular ∧ ∀ i, star (p.1 i i)=p.1 i i) ∧
        (p.2.IsLowerTriangular ∧ ∀ i, star (p.2 i i)=p.2 i i)} :=
      (measurable_fst hm).inter (measurable_snd hm)
    rw [show ν t = (π t).map (crossoverConeCoupledEulerFactorReadout k r ht) by simp only [ν,dite_eq_left ht],
      ProbabilityMeasure.toMeasure_map,ae_map_iff
        (measurable_crossoverConeCoupledEulerFactorReadout k r ht).aemeasurable hm']
    apply ae_of_all
    intro p
    exact ⟨⟨crossoverConeClippedEulerFactorReadout_lower k r _,crossoverConeClippedEulerFactorReadout_realDiag k r _⟩,
      crossoverConeIsotropicEulerFactorReadout_lower_and_realDiag k ht p.2⟩
  let ε := min 1 (ρ^2)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hTime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ ε := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),nhdsWithin_le_nhds (gt_mem_nhds hε)]
      with t ht ht'
    exact ⟨ht,ht'.le⟩
  have hBound (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ ε) :
      CrossoverConeFactorDisplacementSecondMoments (ν t) (C*t) (C*t)
        (crossoverConeFactorCouplingSquareError (ν t)) ∧
      crossoverConeFactorCouplingSquareError (ν t) ≤
        8*t*(∫ q : E[k+1] × E[k+1], ‖q.1-q.2‖^2 ∂(π t : Measure (E[k+1] × E[k+1]))) +
          A*t^2*S := by
    let P := (π t : Measure (E[k+1] × E[k+1]))
    have ht₂ : t ≤ 1 := ht₁.trans (min_le_left _ _)
    obtain ⟨hμ,hμBound⟩ := hB ht ht₂
    have hF' : P.map Prod.fst = (μ t : Measure E[k+1]) := congrArg Subtype.val (hF t)
    have hS' : P.map Prod.snd = (γ : Measure E[k+1]) := congrArg Subtype.val (hS t)
    have hL : MemLp (Prod.fst : E[k+1] × E[k+1] → E[k+1]) 4 P :=
      (hF' ▸ hμ).comp_of_map measurable_fst.aemeasurable
    have hR : MemLp (Prod.snd : E[k+1] × E[k+1] → E[k+1]) 4 P :=
      (hS' ▸ hγ).comp_of_map measurable_snd.aemeasurable
    have hPowL (m : ℕ) : (∫ q : E[k+1] × E[k+1], ‖q.1‖^m ∂P) =
        ∫ u : E[k+1], ‖u‖^m ∂(μ t : Measure E[k+1]) := by
      rw [← hF']
      exact (integral_map measurable_fst.aemeasurable (continuous_norm.pow m).aestronglyMeasurable).symm
    have hPowR (m : ℕ) : (∫ q : E[k+1] × E[k+1], ‖q.2‖^m ∂P) =
        ∫ u : E[k+1], ‖u‖^m ∂(γ : Measure E[k+1]) := by
      rw [← hS']
      exact (integral_map measurable_snd.aemeasurable (continuous_norm.pow m).aestronglyMeasurable).symm
    have hL₄ : (∫ q : E[k+1] × E[k+1], ‖q.1‖^4 ∂P) ≤ B := (hPowL 4).trans_le hμBound
    have hR₄ : (∫ q : E[k+1] × E[k+1], ‖q.2‖^4 ∂P) = D := hPowR 4
    have hP₄ : 1+(∫ q : E[k+1] × E[k+1], ‖q.1‖^4 ∂P)+(∫ q : E[k+1] × E[k+1], ‖q.2‖^4 ∂P) ≤ S := by
      unfold S
      linarith only [hL₄,hR₄]
    have hSecond (f : E[k+1] × E[k+1] → E[k+1]) (hLp : MemLp f 4 P)
        (h4 : (∫ q, ‖f q‖^4 ∂P) ≤ B+D) : (∫ q, ‖f q‖^2 ∂P) ≤ S := by
      have h₂ : Integrable (fun q ↦ ‖f q‖^2) P := (hLp.mono_exponent (by norm_num)).integrable_norm_pow (by decide)
      have h₄ : Integrable (fun q ↦ ‖f q‖^4) P := hLp.integrable_norm_pow (by decide)
      calc
        _ ≤ ∫ q, (1:ℝ)+‖f q‖^4 ∂P := integral_mono h₂ ((integrable_const _).add h₄)
          (fun q ↦ by nlinarith only [sq_nonneg (‖f q‖^2-1/2)])
        _ ≤ _ := by
          rw [integral_add (integrable_const _) h₄,integral_const,probReal_univ,one_smul]
          unfold S
          linarith only [h4]
    have hLL := hSecond _ hL (hL₄.trans (le_add_of_nonneg_right hD₀))
    have hRR := hSecond _ hR (hR₄.le.trans (le_add_of_nonneg_left hB₀))
    have hM' := hM ht ht₁ (π t) hL hR
    dsimp only at hM'
    have hQcoeff (X x : ℝ) (hX : X ≤ S) (hx : x ≤ S) :
        8*t*X + A*t^2*x ≤ C*t := by
      have hA' := mul_le_mul_of_nonneg_left hx (show 0 ≤ A*t^2 by positivity)
      have hX' := mul_le_mul_of_nonneg_left hX (show 0 ≤ 8*t by positivity)
      have htS : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₂)]
      have hAS := mul_le_mul_of_nonneg_left htS (mul_nonneg hA hS₀)
      unfold C
      nlinarith only [hA',hX',hAS]
    have hA' := mul_le_mul_of_nonneg_left hP₄ (show 0 ≤ A*t^2 by positivity)
    have hEq : ν t = (π t).map (crossoverConeCoupledEulerFactorReadout k r ht) := by
      simp only [ν,dite_eq_left ht]
    rw [← hEq] at hM'
    refine ⟨⟨hM'.left_memLp,hM'.right_memLp,hM'.diff_memLp,
      hM'.left_square.trans (hQcoeff _ _ hLL hP₄),
      hM'.right_square.trans (hQcoeff _ _ hRR hP₄),le_rfl⟩,?_⟩
    change (∫ p : Z[k+1], ‖p.1-p.2‖^2 ∂(ν t : Measure Z[k+1])) ≤ _
    exact hM'.diff_square.trans (add_le_add le_rfl hA')
  refine ⟨r,hr,ν,C,by unfold C; positivity,hMargL,hMargR,hShape,?_,?_⟩
  · filter_upwards [hTime] with t ht using (hBound t ht.1 ht.2).1
  · have hUpper : Tendsto (fun t ↦ 8*(∫ q : E[k+1] × E[k+1], ‖q.1-q.2‖^2
          ∂(π t : Measure (E[k+1] × E[k+1]))) + A*S*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hTime₀ : Tendsto (fun t : ℝ ↦ A*S*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have hId : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
          (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 (0:ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
        simpa only [mul_zero] using hId.const_mul (A*S)
      simpa only [mul_zero,zero_add] using (hDiff.const_mul 8).add hTime₀
    refine squeeze_zero' ?_ ?_ hUpper
    · filter_upwards [hTime] with t ht
      exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) ht.1.le
    · filter_upwards [hTime] with t ht
      apply (div_le_iff₀ ht.1).mpr
      exact (hBound t ht.1 ht.2).2.trans_eq (by ring)

end NHBandPoisson
