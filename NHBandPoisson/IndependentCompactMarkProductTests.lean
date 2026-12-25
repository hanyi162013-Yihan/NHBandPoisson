module

public import NHBandPoisson.CompactProductTestDensity
public import NHBandPoisson.CompactCharacteristicCovarianceTests
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Independence of a scalar characteristic mark from compact
observations on each segment extends to the finite product of segments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem tendsto_finsetProd_sub_zero_of_bounded {I : Type*} (s : Finset I)
    (a b : ℕ→I→ℂ) (C : ℝ)
    (ha : ∀ n i,‖a n i‖≤C) (hb : ∀ n i,‖b n i‖≤C)
    (h : ∀ i∈s,Tendsto (fun n ↦ a n i-b n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∏ i∈s,a n i)-(∏ i∈s,b n i)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hA : IsBoundedUnder (·≤·) atTop (fun n ↦ ‖∏ j∈s,a n j‖) := by
      refine ⟨C^s.card,Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
      rw [norm_prod,← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ha n j)
    have hB : IsBoundedUnder (·≤·) atTop (fun n ↦ ‖b n i‖) :=
      ⟨C,Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ hb n i)⟩
    have hI := h i (Finset.mem_insert_self i s)
    have hT := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have h₁ := hI.zero_mul_isBoundedUnder_le hA
    have h₂ := isBoundedUnder_le_mul_tendsto_zero hB hT
    rw [← zero_add (0:ℂ)]
    refine (h₁.add h₂).congr fun n ↦ ?_
    simp only [Finset.prod_insert hi]
    ring

set_option maxHeartbeats 18000000 in
theorem tendsto_integral_of_independent_compactSegmentCovariances
    {I G : Type*} [Fintype I] [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {X : ℕ→I→Type*} [∀ n i,MeasurableSpace (X n i)]
    (μ : ∀ n i,Measure (X n i)) [∀ n i,IsProbabilityMeasure (μ n i)]
    (u : ∀ n i,X n i→G) (c : ∀ n i,X n i→ℂ)
    (hu : ∀ n i,Measurable (u n i)) (hc : ∀ n i,Measurable (c n i)) (hC : ∀ n i x,‖c n i x‖≤1)
    (h : ∀ i (f : C(G,ℂ)),Tendsto (fun n ↦
      (∫ x,c n i x*f (u n i x) ∂μ n i)-
        (∫ x,c n i x ∂μ n i)*(∫ x,f (u n i x) ∂μ n i)) atTop (𝓝 0))
    (f : C(I→G,ℂ)) :
    let ν n := Measure.pi (μ n)
    let U n (x : ∀ i,X n i) (i : I) := u n i (x i)
    let C n (x : ∀ i,X n i) := ∏ i,c n i (x i)
    Tendsto (fun n ↦ (∫ x,C n x*f (U n x) ∂ν n)-(∫ x,C n x ∂ν n)*(∫ x,f (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν U C
  have hU (n : ℕ) : Measurable (U n) :=
    measurable_pi_iff.mpr fun i ↦ (hu n i).comp (measurable_pi_apply i)
  have hc₁ (n : ℕ) : Measurable (C n) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hc n i).comp (measurable_pi_apply i)
  have hc₂ (n : ℕ) (x : ∀ i,X n i) : ‖C n x‖≤1 := by
    unfold C
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hC n i (x i))
  let F n := compactCharacteristicCovarianceCLM (ν n) (hU n) (hc₁ n) (hc₂ n)
  change Tendsto (fun n ↦ F n f) atTop (𝓝 0)
  refine tendsto_continuousLinearMap_apply_zero_of_dense_span
    (dense_compactProductCoordinateTests_span I G) F 2
    (fun n ↦ norm_compactCharacteristicCovarianceCLM_le (ν n) (hU n) (hc₁ n) (hc₂ n)) ?_ f
  intro g hg
  obtain ⟨gᵢ,hgᵢ⟩ := hg
  let a (n : ℕ) (i : I) := ∫ x,c n i x*gᵢ i (u n i x) ∂μ n i
  let b (n : ℕ) (i : I) := (∫ x,c n i x ∂μ n i)*(∫ x,gᵢ i (u n i x) ∂μ n i)
  let D := ∑ i,‖gᵢ i‖
  have hA (n : ℕ) (i : I) : ‖a n i‖≤D := by
    have hB (x : X n i) : ‖c n i x*gᵢ i (u n i x)‖≤‖gᵢ i‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hC n i x)).trans ((gᵢ i).norm_coe_le_norm _)
    have H : ‖a n i‖≤‖gᵢ i‖ := by
      simpa only [a,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ n i) (ae_of_all _ hB)
    exact H.trans (Finset.single_le_sum (fun j _ ↦ norm_nonneg (gᵢ j)) (Finset.mem_univ i))
  have hB (n : ℕ) (i : I) : ‖b n i‖≤D := by
    have h₁ : ‖∫ x,c n i x ∂μ n i‖≤1 := by
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ n i) (ae_of_all _ (hC n i))
    have h₂ : ‖∫ x,gᵢ i (u n i x) ∂μ n i‖≤‖gᵢ i‖ := by
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ n i)
        (ae_of_all _ fun x ↦ (gᵢ i).norm_coe_le_norm (u n i x))
    unfold b
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂).trans
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (gᵢ j)) (Finset.mem_univ i))
  have hL := tendsto_finsetProd_sub_zero_of_bounded Finset.univ a b D hA hB (fun i _ ↦ h i (gᵢ i))
  refine hL.congr fun n ↦ ?_
  have h₁ : (∫ x,C n x*g (U n x) ∂ν n)=∏ i,a n i := by
    simp only [C,U,hgᵢ,← Finset.prod_mul_distrib]
    exact integral_fintype_prod_eq_prod (fun i x ↦ c n i x*gᵢ i (u n i x))
  have h₂ : (∫ x,C n x ∂ν n)*(∫ x,g (U n x) ∂ν n)=∏ i,b n i := by
    rw [Finset.prod_mul_distrib]
    simp only [C,U,hgᵢ]
    rw [integral_fintype_prod_eq_prod (c n),integral_fintype_prod_eq_prod (fun i x ↦ gᵢ i (u n i x))]
  change _ = (∫ x,C n x*g (U n x) ∂ν n)-(∫ x,C n x ∂ν n)*(∫ x,g (U n x) ∂ν n)
  rw [h₁,h₂]

end NHBandPoisson
