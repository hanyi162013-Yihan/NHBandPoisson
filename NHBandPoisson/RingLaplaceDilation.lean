module

public import NHBandPoisson.CompactTestDilation

/-! Local first moments control changes of scale in the periodic
spectral Laplace functional. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 1450000 in
theorem tendsto_ringLaplace_dilation_gap (W L : ℕ → ℕ) (z : ℕ → ℂ) (s r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 1))
    (hMean : ∀ b : ℂ → ℝ, Continuous b → HasCompactSupport b → (∀ w,0≤b w) → (∀ w,b w≤1) →
      ∃ C>0, ∀ᶠ n in atTop,
        (∫ A : BandMatrix (W n) (L n), ∑ j, b ((s n:ℂ)*(orderedEigenvalues A j-z n))
          ∂matrixLaw (W n) (L n))≤C)
    {f : ℂ → ℝ} (hf : Continuous f) (hF : HasCompactSupport f) (hf₀ : ∀ w,0≤f w) :
    Tendsto (fun n ↦
      (∫ A : BandMatrix (W n) (L n), Real.exp (-∑ j, f (((r n*s n:ℝ):ℂ)*(orderedEigenvalues A j-z n)))
        ∂matrixLaw (W n) (L n))-
      (∫ A : BandMatrix (W n) (L n), Real.exp (-∑ j, f ((s n:ℂ)*(orderedEigenvalues A j-z n)))
        ∂matrixLaw (W n) (L n))) atTop (𝓝 0) := by
  obtain ⟨b,hb,hbC,hb₀,hb₁,hbApprox⟩ := exists_compactTest_dilation_bound hr hf hF
  obtain ⟨C,hC,hBound⟩ := hMean b hb hbC hb₀ hb₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(2*C)
  have hη : 0<η := by unfold η; positivity
  filter_upwards [hBound,hbApprox η hη] with n hBn hApprox
  let μ := matrixLaw (W n) (L n)
  let J := Fin (Fintype.card (Site (W n) (L n)))
  let X (A : BandMatrix (W n) (L n)) (j : J) := (s n:ℂ)*(orderedEigenvalues A j-z n)
  let P (A : BandMatrix (W n) (L n)) := Real.exp (-∑ j, f ((r n:ℂ)*X A j))
  let Q (A : BandMatrix (W n) (L n)) := Real.exp (-∑ j, f (X A j))
  let B (A : BandMatrix (W n) (L n)) := ∑ j,b (X A j)
  have hX (j : J) : Measurable (fun A ↦ X A j) :=
    ((measurable_orderedEigenvalues.eval (a := j)).sub_const (z n)).const_mul _
  have hExp {g : ℂ → ℝ} (hg : Measurable g) (hg₀ : ∀ w,0≤g w) :
      Integrable (fun A ↦ Real.exp (-∑ j : J,g (X A j))) μ := by
    have hS : Measurable (fun A ↦ ∑ j : J,g (X A j)) :=
      Finset.measurable_fun_sum _ fun j _ ↦ hg.comp (hX j)
    refine (integrable_const (μ := μ) (1:ℝ)).mono' hS.neg.exp.aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ hg₀ (X A j)))
  have hP : Integrable P μ := hExp (hf.measurable.comp (measurable_id.const_mul (r n:ℂ))) fun w ↦ hf₀ _
  have hQ : Integrable Q μ := hExp hf.measurable hf₀
  have hB : Integrable B μ := by
    unfold B
    apply integrable_finsetSum
    intro j _
    refine (integrable_const (μ := μ) (1:ℝ)).mono' (hb.measurable.comp (hX j)).aestronglyMeasurable
      (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb₀ _)]
    exact hb₁ _
  have hPoint (A : BandMatrix (W n) (L n)) : |P A-Q A|≤η*B A := by
    unfold P Q B
    refine (abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg fun j _ ↦ hf₀ _)
      (Finset.sum_nonneg fun j _ ↦ hf₀ _)).trans ?_
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hApprox (X A j))
  have hErr : |(∫ A,P A ∂μ)-(∫ A,Q A ∂μ)|≤η*C := by
    rw [← integral_sub hP hQ]
    calc
      _ ≤ ∫ A, |P A-Q A| ∂μ := by
        rw [← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun A ↦ P A-Q A)
      _ ≤ ∫ A, η*B A ∂μ := integral_mono ((hP.sub hQ).abs) (hB.const_mul η) hPoint
      _ = η*(∫ A,B A ∂μ) := integral_const_mul _ _
      _ ≤ η*C := mul_le_mul_of_nonneg_left hBn hη.le
  rw [Real.dist_eq,sub_zero]
  have hScale (A : BandMatrix (W n) (L n)) (j : J) :
      ((r n*s n:ℝ):ℂ)*(orderedEigenvalues A j-z n)=(r n:ℂ)*X A j := by
    unfold X
    rw [Complex.ofReal_mul,mul_assoc]
  simp_rw [hScale]
  change |(∫ A,P A ∂μ)-(∫ A,Q A ∂μ)|<ε
  have hηC : η*C=ε/2 := by
    unfold η
    field_simp [hC.ne']
  exact hErr.trans_lt (by rw [hηC]; linarith)

end NHBandPoisson
