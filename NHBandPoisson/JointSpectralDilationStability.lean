module

public import NHBandPoisson.JointSpectralPointProcessLaw
public import NHBandPoisson.CompactTestDilation

/-! Separate deterministic scale factors tending to one leave a
joint spectral Laplace limit unchanged under local first-moment bounds. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I]

theorem jointLaplaceTestFunction_jointScaledBandConfiguration {W L : ℕ}
    (s : I → ℝ) (z : I → ℂ) (A : BandMatrix W L) (f : I → PlanarLaplaceTest) :
    jointLaplaceTestFunction f (jointScaledBandConfiguration s z A) =
      Real.exp (-(∑ i,∑ j,(f i).val ((s i:ℂ)*(orderedEigenvalues A j-z i)))) := by
  change (∏ i,Real.exp (-testIntegral (f i).val
    (ofFinite (fun j ↦ (s i:ℂ)*(orderedEigenvalues A j-z i))))) = _
  simp_rw [testIntegral_ofFinite,← Real.exp_sum,Finset.sum_neg_distrib]

theorem integral_jointLaplaceTestFunction_jointScaledBandSpectralPointProcessLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : I → ℝ) (z : I → ℂ) (f : I → PlanarLaplaceTest) :
    (∫ p,jointLaplaceTestFunction f p ∂jointScaledBandSpectralPointProcessLaw μ s z) =
      ∫ A,jointLaplaceTestFunction f (jointScaledBandConfiguration s z A) ∂μ :=
  integral_map (measurable_jointScaledBandConfiguration s z).aemeasurable
    (jointLaplaceTestFunction f).continuous.measurable.aestronglyMeasurable

set_option maxHeartbeats 1800000 in
theorem tendsto_jointSpectralLaplace_dilation_gap
    (W L : ℕ → ℕ) (μ : ∀ n,Measure (BandMatrix (W n) (L n))) [∀ n,IsProbabilityMeasure (μ n)]
    (z : ℕ → I → ℂ) (s r : ℕ → I → ℝ)
    (hr : ∀ i,Tendsto (fun n ↦ r n i) atTop (𝓝 1))
    (hMean : ∀ (i : I) (b : ℂ → ℝ),Continuous b → HasCompactSupport b → (∀ w,0≤b w) → (∀ w,b w≤1) →
      ∃ C>0,∀ᶠ n in atTop,(∫ A,∑ j,b ((s n i:ℂ)*(orderedEigenvalues A j-z n i)) ∂μ n)≤C)
    (f : I → PlanarLaplaceTest) :
    Tendsto (fun n ↦
      (∫ p,jointLaplaceTestFunction f p ∂jointScaledBandSpectralPointProcessLaw (μ n)
        (fun i ↦ r n i*s n i) (z n))-
      (∫ p,jointLaplaceTestFunction f p ∂jointScaledBandSpectralPointProcessLaw (μ n) (s n) (z n)))
      atTop (𝓝 0) := by
  classical
  have hB (i : I) := exists_compactTest_dilation_bound (hr i) (f i).val.continuous (f i).val.hasCompactSupport
  choose b hb hbC hb₀ hb₁ hApprox using hB
  choose C hC hMean' using (fun i ↦ hMean i (b i) (hb i) (hbC i) (hb₀ i) (hb₁ i))
  let D := 1+∑ i,C i
  have hD : 0<D := by
    have h : 0≤∑ i,C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
    linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(2*D)
  have hη : 0<η := by unfold η; positivity
  filter_upwards [Filter.eventually_all.mpr (fun i ↦ hApprox i η hη),
    Filter.eventually_all.mpr hMean'] with n hApp hBn
  let X (i : I) (A : BandMatrix (W n) (L n)) (j : Fin (Fintype.card (Site (W n) (L n)))) :=
    (s n i:ℂ)*(orderedEigenvalues A j-z n i)
  let F := jointLaplaceTestFunction f
  let P (A : BandMatrix (W n) (L n)) := F (jointScaledBandConfiguration (fun i ↦ r n i*s n i) (z n) A)
  let Q (A : BandMatrix (W n) (L n)) := F (jointScaledBandConfiguration (s n) (z n) A)
  let G (A : BandMatrix (W n) (L n)) := ∑ i,∑ j,b i (X i A j)
  have hInt (t : I → ℝ) : Integrable (fun A ↦ F (jointScaledBandConfiguration t (z n) A)) (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp
      (measurable_jointScaledBandConfiguration t (z n))).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun A ↦ F.norm_coe_le_norm _)
  have hG₁ (i : I) : Integrable (fun A ↦ ∑ j,b i (X i A j)) (μ n) := by
    apply integrable_finsetSum
    intro j _
    have hX : Measurable (fun A ↦ X i A j) :=
      ((measurable_orderedEigenvalues.eval (a:=j)).sub_const (z n i)).const_mul _
    refine Integrable.of_bound ((hb i).measurable.comp hX).aestronglyMeasurable 1 (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb₀ i _)]
    exact hb₁ i _
  have hG : Integrable G (μ n) := integrable_finsetSum _ fun i _ ↦ hG₁ i
  have hGE : (∫ A,G A ∂μ n)≤D := by
    unfold G
    rw [integral_finsetSum _ (fun i _ ↦ hG₁ i)]
    exact (Finset.sum_le_sum fun i _ ↦ hBn i).trans (le_add_of_nonneg_left zero_le_one)
  have hPt (A : BandMatrix (W n) (L n)) : |P A-Q A|≤η*G A := by
    unfold P Q F G
    rw [jointLaplaceTestFunction_jointScaledBandConfiguration,jointLaplaceTestFunction_jointScaledBandConfiguration]
    have he (i : I) (j : Fin (Fintype.card (Site (W n) (L n)))) :
        ((r n i*s n i:ℝ):ℂ)*(orderedEigenvalues A j-z n i)=(r n i:ℂ)*X i A j := by
      unfold X
      rw [Complex.ofReal_mul,mul_assoc]
    simp_rw [he]
    refine (abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (f i).property _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (f i).property _)).trans ?_
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    change |(∑ j,(f i).val ((r n i:ℂ)*X i A j))-(∑ j,(f i).val (X i A j))|≤η*∑ j,b i (X i A j)
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hApp i (X i A j))
  have hErr : |(∫ A,P A ∂μ n)-(∫ A,Q A ∂μ n)|≤η*D := by
    rw [← integral_sub (hInt _) (hInt _)]
    calc
      _ ≤ ∫ A, |P A-Q A| ∂μ n := by
        rw [← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ n) (fun A ↦ P A-Q A)
      _ ≤ ∫ A,η*G A ∂μ n := integral_mono (((hInt _).sub (hInt _)).abs) (hG.const_mul η) hPt
      _ = η*(∫ A,G A ∂μ n) := integral_const_mul _ _
      _ ≤ η*D := mul_le_mul_of_nonneg_left hGE hη.le
  rw [Real.dist_eq,sub_zero,integral_jointLaplaceTestFunction_jointScaledBandSpectralPointProcessLaw,
    integral_jointLaplaceTestFunction_jointScaledBandSpectralPointProcessLaw]
  change |(∫ A,P A ∂μ n)-(∫ A,Q A ∂μ n)|<ε
  have he : η*D=ε/2 := by unfold η; field_simp
  exact hErr.trans_lt (by rw [he]; linarith)

end NHBandPoisson
