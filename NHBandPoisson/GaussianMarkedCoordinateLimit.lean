module

public import NHBandPoisson.GaussianCoordinateStationarity
public import NHBandPoisson.BoundedJointResampling
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Approximate Gaussian refresh invariance and convergent marginals
give joint convergence with an independent Gaussian vector. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] {X : Type*}

local notation "E" => EuclideanSpace ℝ ι

def markedGaussianCoordinateRefreshTest (v : ℝ≥0) (i : ι) (a : ι → ℝ)
    (H : X × E → ℝ) (p : X × E) : ℝ :=
  H p-∫ x, H (markedGaussianCoordinateRefresh i a (x,p)) ∂gaussianReal 0 v

theorem measurable_markedGaussianCoordinateRefreshTest [MeasurableSpace X]
    (v : ℝ≥0) (i : ι) (a : ι → ℝ) {H : X × E → ℝ} (hH : Measurable H) :
    Measurable (markedGaussianCoordinateRefreshTest v i a H) := by
  have h : Measurable (fun p : (X × E) × ℝ ↦ H (markedGaussianCoordinateRefresh i a (p.2,p.1))) :=
    hH.comp ((measurable_markedGaussianCoordinateRefresh i a).comp measurable_swap)
  exact hH.sub h.stronglyMeasurable.integral_prod_right'.measurable

omit [Fintype ι] in
theorem abs_markedGaussianCoordinateRefreshTest_le [MeasurableSpace X]
    (v : ℝ≥0) (i : ι) (a : ι → ℝ) {H : X × E → ℝ} {B : ℝ} (hB : ∀ p, |H p| ≤ B)
    (p : X × E) : |markedGaussianCoordinateRefreshTest v i a H p| ≤ 2*B := by
  exact (abs_sub _ _).trans ((add_le_add (hB p)
    (abs_integral_le_bound_of_forall_abs_le (gaussianReal 0 v) (fun x ↦ hB _))).trans_eq (by ring))

theorem integral_markedGaussianCoordinateRefreshTest [MeasurableSpace X]
    (P : ProbabilityMeasure (X × E)) (v : ℝ≥0) (i : ι) (a : ι → ℝ)
    {H : X × E → ℝ} (hH : Measurable H) {B : ℝ} (hB : ∀ p, |H p| ≤ B) :
    (∫ p, markedGaussianCoordinateRefreshTest v i a H p ∂(P : Measure (X × E))) =
      (∫ p, H p ∂(P : Measure (X × E)))-
        ∫ p, H p ∂(((centeredGaussianProbability v).prod P).map
          (markedGaussianCoordinateRefresh i a) : Measure (X × E)) := by
  let μ := (P : Measure (X × E))
  let γ := gaussianReal 0 v
  let F := markedGaussianCoordinateRefresh (X := X) i a
  have hF : Measurable F := measurable_markedGaussianCoordinateRefresh _ _
  have hI : Integrable (H ∘ F) (γ.prod μ) :=
    integrable_of_measurable_abs_le (hH.comp hF) (fun _ ↦ hB _)
  have hD : Integrable (fun p ↦ ∫ x, H (F (x,p)) ∂γ) μ := hI.integral_prod_right
  change (∫ p, H p-(∫ x, H (F (x,p)) ∂γ) ∂μ) = (∫ p, H p ∂μ)-∫ p, H p ∂(γ.prod μ).map F
  rw [integral_sub (integrable_of_measurable_abs_le hH hB) hD,
    integral_map hF.aemeasurable hH.aestronglyMeasurable]
  exact congrArg ((∫ p, H p ∂μ) - ·) (integral_prod_symm (H ∘ F) hI).symm

section Weak

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem continuous_markedGaussianCoordinateRefresh (i : ι) (a : ι → ℝ) :
    Continuous (markedGaussianCoordinateRefresh (X := X) i a) :=
  (continuous_fst.comp continuous_snd).prodMk
    ((continuous_gaussianCoordinateRefresh i a).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem isTightMeasureSet_range_of_marginals_tendsto
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
    (P : ℕ → ProbabilityMeasure (X × Y)) {Q : ProbabilityMeasure X} {R : ProbabilityMeasure Y}
    (hQ : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q))
    (hR : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 R)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (X × Y)) : Measure (X × Y)) | μ ∈ range P} := by
  have hT₁ := isTightMeasureSet_of_isCompact_closure
    (hQ.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hQ.isCompact_insert_range.isClosed))
  have hT₂ := isTightMeasureSet_of_isCompact_closure
    (hR.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hR.isCompact_insert_range.isClosed))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT₁ hT₂ ⊢
  intro ε hε
  have hε' : 0 < ε/2 := ENNReal.div_pos_iff.mpr ⟨hε.ne',by finiteness⟩
  obtain ⟨K,hK,h₁⟩ := hT₁ (ε/2) hε'
  obtain ⟨L,hL,h₂⟩ := hT₂ (ε/2) hε'
  refine ⟨K ×ˢ L,hK.prod hL,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  let μ := (P n : Measure (X × Y))
  have hCompl : (K ×ˢ L)ᶜ = Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    ext p
    change ¬ (p.1 ∈ K ∧ p.2 ∈ L) ↔ ¬ p.1 ∈ K ∨ ¬ p.2 ∈ L
    exact not_and_or
  have hp₁ := h₁ (μ.map Prod.fst) ⟨(P n).map Prod.fst,mem_range_self n,rfl⟩
  have hp₂ := h₂ (μ.map Prod.snd) ⟨(P n).map Prod.snd,mem_range_self n,rfl⟩
  rw [Measure.map_apply measurable_fst hK.measurableSet.compl] at hp₁
  rw [Measure.map_apply measurable_snd hL.measurableSet.compl] at hp₂
  rw [hCompl]
  have hSum := (measure_union_le (μ := μ) _ _).trans (add_le_add hp₁ hp₂)
  exact hSum.trans_eq (ENNReal.add_halves _)

set_option maxHeartbeats 9000000 in
theorem tendsto_prod_multivariateGaussian_of_asymptotic_markedCoordinateRefresh
    [DecidableEq ι] (P : ℕ → ProbabilityMeasure (X × E)) (Q : ProbabilityMeasure X)
    (v : ℝ≥0) (hv : 0 < v) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (hDiag : ∀ i, S i i = (v:ℝ))
    (a : ι → ι → ℝ) (hA : ∀ i j, a i j = S i j/(v:ℝ)) (hOne : ∀ i, a i i = 1)
    (hQ : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q))
    (hE : Tendsto (fun n ↦ (P n).map Prod.snd) atTop
      (𝓝 (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure E)))
    (hErr : ∀ (i : ι) {H : X × E → ℝ} {K : ℝ≥0} {B : ℝ},
      LipschitzWith K H → (∀ p, |H p| ≤ B) →
      Tendsto (fun n ↦ ∫ p, markedGaussianCoordinateRefreshTest v i (a i) H p ∂(P n : Measure (X × E)))
        atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 (Q.prod (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure E))) := by
  let γ := centeredGaussianProbability v
  let J (i : ι) (μ : ProbabilityMeasure (X × E)) := (γ.prod μ).map (markedGaussianCoordinateRefresh i (a i))
  have hJ (i : ι) : Continuous (J i) :=
    (ProbabilityMeasure.continuous_map (continuous_markedGaussianCoordinateRefresh _ _)).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk continuous_id))
  have hT := isTightMeasureSet_range_of_marginals_tendsto P hQ hE
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) hT
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨R,_,φ,hφ,hR⟩ := hC.isSeqCompact (x := P ∘ ψ) (fun n ↦ subset_closure (mem_range_self _))
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := hψ.comp hφ.tendsto_atTop
  have hProf : R.map Prod.fst = Q := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hR) (hQ.comp hθ)
  have hInv (i : ι) : (J i R) = R := by
    have hJlim := ((hJ i).tendsto R).comp hR
    have hD : Tendsto (fun _ : ℕ ↦ J i R) atTop (𝓝 R) := by
      apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
      intro H hHB hHL
      obtain ⟨K,hLip⟩ := hHL
      obtain ⟨C,hC⟩ := hHB
      let p₀ : X × E := Classical.choice (nonempty_of_isProbabilityMeasure (R : Measure (X × E)))
      have hHB' (p : X × E) : |H p| ≤ C+|H p₀| := by
        have h := hC p p₀
        rw [Real.dist_eq] at h
        calc
          _ = |(H p-H p₀)+H p₀| := by rw [sub_add_cancel]
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add h le_rfl)
      have hPtest := tendsto_iff_forall_lipschitz_integral_tendsto.mp hR H ⟨C,hC⟩ ⟨K,hLip⟩
      have hJtest := tendsto_iff_forall_lipschitz_integral_tendsto.mp hJlim H ⟨C,hC⟩ ⟨K,hLip⟩
      have hZ := (hErr i hLip hHB').comp hθ
      have hSub := hPtest.sub hJtest
      have he := tendsto_nhds_unique hSub (hZ.congr fun n ↦
        integral_markedGaussianCoordinateRefreshTest (P (θ n)) v i (a i) hLip.continuous.measurable hHB')
      exact (sub_eq_zero.mp he).symm ▸ tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds hD
  have hR' := eq_prod_multivariateGaussian_of_stationary_markedCoordinateRefresh R v hv S hS hDiag
    a hA hOne (fun i ↦ congrArg ProbabilityMeasure.toMeasure (hInv i))
  exact ⟨φ,by rw [← hProf,← hR']; exact hR⟩

end Weak

end NHBandPoisson
