module

public import NHBandPoisson.WeakObservationLawStability
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! In a weak limit of joint laws with fixed first marginal, an
integrable density depending only on the first coordinate can be
inserted into every joint law and into the limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_mul_of_fixed_first_marginal
    {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace (X × Y)]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {P : ℕ → ProbabilityMeasure (X × Y)} {Q : ProbabilityMeasure (X × Y)}
    (hP : ∀ n, (P n : Measure (X × Y)).map Prod.fst = μ)
    (hQ : (Q : Measure (X × Y)).map Prod.fst = μ)
    (hT : Tendsto P atTop (𝓝 Q))
    {d : X → ℝ} (hd : Integrable d μ) (b : BoundedContinuousFunction (X × Y) ℝ) :
    Tendsto (fun n ↦ ∫ p, d p.1*b p ∂(P n : Measure (X × Y))) atTop
      (𝓝 (∫ p, d p.1*b p ∂(Q : Measure (X × Y)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := ‖b‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := ε/(4*B)
  obtain ⟨g,hg,hgI⟩ := hd.exists_boundedContinuous_integral_sub_le (show 0 < δ by
    dsimp [δ]; positivity)
  let c := (g.compContinuous ⟨Prod.fst,continuous_fst⟩)*b
  have hc (p : X × Y) : c p = g p.1*b p := rfl
  have hApprox (R : ProbabilityMeasure (X × Y)) (hR : (R : Measure (X × Y)).map Prod.fst = μ) :
      dist (∫ p, d p.1*b p ∂(R : Measure (X × Y))) (∫ p, c p ∂(R : Measure (X × Y))) ≤ ε/4 := by
    let ν := (R : Measure (X × Y))
    have hd₁ : Integrable (fun p : X × Y ↦ d p.1) ν :=
      (hR.symm ▸ hd).comp_measurable measurable_fst
    have hg₁ : Integrable (fun p : X × Y ↦ g p.1) ν :=
      (hR.symm ▸ hgI).comp_measurable measurable_fst
    have hdMul : Integrable (fun p : X × Y ↦ d p.1*b p) ν := by
      apply hd₁.mul_bdd (c := ‖b‖) b.continuous.measurable.aestronglyMeasurable
      exact ae_of_all _ b.norm_coe_le_norm
    have hcI : Integrable c ν := Integrable.of_bound c.continuous.measurable.aestronglyMeasurable ‖c‖
      (ae_of_all _ c.norm_coe_le_norm)
    have hE (p : X × Y) : ‖d p.1*b p-c p‖ ≤ B*‖d p.1-g p.1‖ := by
      rw [hc,← sub_mul,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((b.norm_coe_le_norm p).trans (by dsimp [B]; linarith)) (norm_nonneg _)
    rw [Real.dist_eq,← integral_sub hdMul hcI]
    calc
      _ ≤ ∫ p, ‖d p.1*b p-c p‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ p, B*‖d p.1-g p.1‖ ∂ν :=
        integral_mono (hdMul.sub hcI).norm ((hd₁.sub hg₁).norm.const_mul B) hE
      _ = B*(∫ x, ‖d x-g x‖ ∂μ) := by
        rw [integral_const_mul,← hR,integral_map measurable_fst.aemeasurable]
        rw [hR]
        exact (hd.sub hgI).norm.aestronglyMeasurable
      _ ≤ _ := (mul_le_mul_of_nonneg_left hg hB.le).trans_eq (by dsimp [δ]; field_simp [hB.ne'])
  have ht := Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hT c)
    (ε/2) (by positivity)
  filter_upwards [ht] with n hn
  have h₁ := hApprox (P n) (hP n)
  have h₂ := hApprox Q hQ
  have h₃ := dist_triangle
    (∫ p, d p.1*b p ∂(P n : Measure (X × Y))) (∫ p, c p ∂(P n : Measure (X × Y)))
    (∫ p, d p.1*b p ∂(Q : Measure (X × Y)))
  have h₄ := dist_triangle
    (∫ p, c p ∂(P n : Measure (X × Y))) (∫ p, c p ∂(Q : Measure (X × Y)))
    (∫ p, d p.1*b p ∂(Q : Measure (X × Y)))
  rw [dist_comm (∫ p, c p ∂(Q : Measure (X × Y)))] at h₄
  linarith only [h₁,h₂,h₃,h₄,hn]

theorem tendsto_graphLaw_of_absolutelyContinuous
    {X Y Z : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace (X × Y)]
    [MeasurableSpace Z] {P R : ProbabilityMeasure X} [(P : Measure X).WeaklyRegular]
    (hAC : (R : Measure X) ≪ (P : Measure X)) (S : ProbabilityMeasure Z)
    {F : ℕ → X → Y} (hF : ∀ n, Measurable (F n))
    {G : X × Z → Y} (hG : Measurable G)
    (hT : Tendsto (fun n ↦ P.map (fun x ↦ (x,F n x))) atTop
      (𝓝 ((P.prod S).map (fun p ↦ (p.1,G p))))) :
    Tendsto (fun n ↦ R.map (fun x ↦ (x,F n x))) atTop
      (𝓝 ((R.prod S).map (fun p ↦ (p.1,G p)))) := by
  let μ := (P : Measure X)
  let ν := (R : Measure X)
  let σ := (S : Measure Z)
  let D := ν.rnDeriv μ
  let d (x : X) := (D x).toReal
  let A (n : ℕ) (x : X) := (x,F n x)
  let B (p : X × Z) := (p.1,G p)
  have hA (n : ℕ) : Measurable (A n) := measurable_id.prodMk (hF n)
  have hB : Measurable B := measurable_fst.prodMk hG
  have hD : Measurable D := Measure.measurable_rnDeriv _ _
  have hI : Integrable d μ := by
    simpa only [mul_one] using
      (integrable_toReal_rnDeriv_mul_iff hAC).mpr (integrable_const (1:ℝ))
  have hFst (n : ℕ) : ((P.map (A n) : ProbabilityMeasure (X × Y)) : Measure (X × Y)).map Prod.fst = μ := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst (hA n)]
    exact Measure.map_id
  have hFst' : (((P.prod S).map B : ProbabilityMeasure (X × Y)) : Measure (X × Y)).map Prod.fst = μ := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst hB]
    change (μ.prod σ).map Prod.fst = μ
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro b
  have h := tendsto_integral_mul_of_fixed_first_marginal hFst hFst' hT hI b
  have hdMeas : Measurable (fun p : X × Y ↦ d p.1*b p) :=
    (hD.ennreal_toReal.comp measurable_fst).mul b.continuous.measurable
  have hd (n : ℕ) : (∫ p, d p.1*b p ∂((P.map (A n) : ProbabilityMeasure (X × Y)) : Measure (X × Y))) =
      ∫ p, b p ∂((R.map (A n) : ProbabilityMeasure (X × Y)) : Measure (X × Y)) := by
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      integral_map (hA n).aemeasurable hdMeas.aestronglyMeasurable,
      integral_map (hA n).aemeasurable b.continuous.measurable.aestronglyMeasurable]
    exact integral_toReal_rnDeriv_mul hAC
  have hd' : (∫ p, d p.1*b p ∂(((P.prod S).map B : ProbabilityMeasure (X × Y)) : Measure (X × Y))) =
      ∫ p, b p ∂(((R.prod S).map B : ProbabilityMeasure (X × Y)) : Measure (X × Y)) := by
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      integral_map hB.aemeasurable hdMeas.aestronglyMeasurable,
      integral_map hB.aemeasurable b.continuous.measurable.aestronglyMeasurable]
    change (∫ p, d p.1*b (B p) ∂μ.prod σ) = ∫ p, b (B p) ∂ν.prod σ
    have hEq : ν.prod σ = (μ.prod σ).withDensity (D ∘ Prod.fst) := by
      rw [← Measure.withDensity_rnDeriv_eq ν μ (show ν ≪ μ from hAC),prod_withDensity_left hD]
      rfl
    have hFin : ∀ᵐ p ∂μ.prod σ, D p.1 < ⊤ := by
      have hμ : (μ.prod σ).map Prod.fst = μ := by rw [Measure.map_fst_prod,measure_univ,one_smul]
      have hν : ∀ᵐ x ∂(μ.prod σ).map Prod.fst, D x < ⊤ := hμ.symm ▸ Measure.rnDeriv_lt_top _ _
      exact (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_lt hD measurable_const)).mp hν
    rw [hEq,integral_withDensity_eq_integral_toReal_smul (hD.comp measurable_fst) hFin]
    rfl
  rw [← hd']
  exact h.congr hd

end NHBandPoisson
