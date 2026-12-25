module

public import NHBandPoisson.CrossoverPositiveDefectRetainedField
public import NHBandPoisson.CrossoverOpenFrameGaussianMoments

/-! The disjoint open-chain transfer bound gives all fixed exponential
moments of the greedy count for the completed positive defect law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Kronecker

namespace NHBandPoisson

set_option maxHeartbeats 2300000 in
theorem exists_lintegral_exp_crossoverPositiveDefectGaussianGreedyCount_le
    (k : ℕ) {δ c b : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hb : 0 ≤ b) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ p : ℝ, 0 ≤ p → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {n : ℕ}, 0 < n → ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → (n:ℝ)/W ≤ b →
        ∀ (D : Finset (Fin n)),
      let A := crossoverPositiveDefectPrecision k q c D
      let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × GinibreHermitianComponent (k+1)))
        ((2*W)⁻¹ • A⁻¹)
      (∫⁻ x, ENNReal.ofReal (Real.exp (p*(crossoverOpenFrameGreedyIntervalCount τ
        (crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection D x)):ℝ))) ∂μ) ≤ C := by
  let a := min (δ/9) c
  have ha : 0 < a := lt_min (by positivity) hc
  obtain ⟨τ,hτ,H⟩ := exists_lintegral_exp_crossoverOpenFrameGaussianGreedyCount_le
    (k+1) (b:=b/a) (div_nonneg hb ha.le)
  refine ⟨τ,hτ,?_⟩
  intro p hp
  obtain ⟨C,hC,HC⟩ := H p hp
  refine ⟨C,hC,?_⟩
  intro n hn q W hq hBulk hW hRatio D A μ
  let J := Fin n
  let K := GinibreHermitianComponent (k+1)
  let v : ℝ≥0 := ⟨(a*W)⁻¹,by positivity⟩
  let S := (2*W)⁻¹ • (crossoverDefectPrecision q c D)⁻¹
  let M := crossoverRetainedSiteProjection (U:=K) D
  have hv : 0 < v := inv_pos.mpr (mul_pos ha hW)
  have hnv : (n:ℝ)*(v:ℝ) ≤ b/a := by
    calc
      _ = ((n:ℝ)/W)/a := by change (n:ℝ)*(a*W)⁻¹ = _; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hRatio ha.le
  obtain ⟨hS,hSV⟩ := crossoverDefectPrecision_shifted_covariance_bounds
    hq hδ hδ₁ hBulk hc hc₁ hW (d:=0) (by positivity : 0 ≤ min (δ/9) c/2) D
  simp only [zero_smul,sub_zero] at hS hSV
  have hP := crossoverRetainedSiteCovariance_bounds D hS.posSemidef hSV v.coe_nonneg
  have hM := measurePreserving_crossoverRetainedSiteProjection (U:=K) D hS.posSemidef
  have hμ : μ = multivariateGaussian (0 : EuclideanSpace ℝ (J × K))
      (S ⊗ₖ (1 : Matrix K K ℝ)) := by
    unfold μ A
    rw [crossoverPositiveDefectCovariance_eq_tensor]
  let f (x : EuclideanSpace ℝ (J × K)) :=
    ENNReal.ofReal (Real.exp (p*(crossoverOpenFrameGreedyIntervalCount τ
      (crossoverOpenFrameGaussianField x):ℝ)))
  have hf : Measurable f := (Real.measurable_exp.comp
    (((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_crossoverOpenFrameGreedyIntervalCount τ).comp
        measurable_crossoverOpenFrameGaussianField)).const_mul p)).ennreal_ofReal
  change (∫⁻ x, f (M x) ∂μ) ≤ C
  rw [hμ,← lintegral_map hf hM.measurable,hM.map_eq]
  exact HC hn hv hnv hP.1 hP.2

end NHBandPoisson
