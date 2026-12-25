module

public import NHBandPoisson.ProportionalPartitionLaplaceAgreement
public import Mathlib.Algebra.BigOperators.Option

/-! In the joint limit, the intact periodic spectrum equals the
superposition of the independent limiting spectra of its cut pieces. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I]

def withParentSpectrum (x : PlanarVagueMeasure) (q : I → PlanarVagueMeasure) :
    Option I → PlanarVagueMeasure :=
  fun i ↦ i.elim x q

def withSuperposedSpectrum (q : I → PlanarVagueMeasure) : Option I → PlanarVagueMeasure :=
  withParentSpectrum (superpose q) q

theorem continuous_withSuperposedSpectrum : Continuous (withSuperposedSpectrum (I:=I)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_superpose
  | some i => exact continuous_apply i

omit [Fintype I] in
theorem measurable_withParentSpectrum {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → PlanarVagueMeasure} {Y : Ω → I → PlanarVagueMeasure}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun A ↦ withParentSpectrum (X A) (Y A)) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact hX
  | some i => exact (measurable_pi_apply i).comp hY

private theorem abs_jointLaplace_withParent_sub_le
    (x y : PlanarVagueMeasure) (q : I → PlanarVagueMeasure) (f : Option I → PlanarLaplaceTest) :
    |jointLaplaceTestFunction f (withParentSpectrum x q)-jointLaplaceTestFunction f (withParentSpectrum y q)|≤
      |(laplace x (f none):ℝ)-(laplace y (f none):ℝ)| := by
  classical
  have hU : (Finset.univ : Finset (Option I))=Finset.insertNone (Finset.univ : Finset I) := by
    ext i
    cases i <;> simp
  let G i := (laplace (q i) (f (some i)):ℝ)
  have hG₀ : 0≤∏ i,G i := Finset.prod_nonneg (fun i _ ↦ (laplace (q i) (f (some i))).property.1)
  have hG₁ : (∏ i,G i)≤1 := Finset.prod_le_one₀
    (fun i _ ↦ (laplace (q i) (f (some i))).property.1) (fun i _ ↦ (laplace (q i) (f (some i))).property.2)
  change |(∏ i,(laplace (withParentSpectrum x q i) (f i):ℝ))-
          (∏ i,(laplace (withParentSpectrum y q i) (f i):ℝ))|≤_
  simp only [hU,Finset.prod_insertNone,withParentSpectrum,Option.elim]
  change |(laplace x (f none):ℝ)*(∏ i,G i)-(laplace y (f none):ℝ)*(∏ i,G i)|≤_
  rw [← sub_mul,abs_mul,abs_of_nonneg hG₀]
  exact mul_le_of_le_one_right (abs_nonneg _) hG₁

theorem tendsto_jointAddedSpectrumObservationLaw
    {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (μ n)]
    (X : ∀ n,Ω n → PlanarVagueMeasure) (Y : ∀ n,Ω n → I → PlanarVagueMeasure)
    (hX : ∀ n,Measurable (X n)) (hY : ∀ n,Measurable (Y n))
    (F : (I→PlanarVagueMeasure) → PlanarVagueMeasure) (hF : Continuous F)
    (ν : ProbabilityMeasure (I→PlanarVagueMeasure))
    (hν : (ν : Measure (I→PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen)
    (hLeaves : Tendsto (fun n ↦ observationLaw (μ n) (hY n)) atTop (𝓝 ν))
    (hGap : ∀ f : PlanarLaplaceTest,Tendsto (fun n ↦
      ∫ A,|(laplace (X n A) f:ℝ)-(laplace (F (Y n A)) f:ℝ)| ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) (measurable_withParentSpectrum (hX n) (hY n)))
      atTop (𝓝 (ν.map (fun q ↦ withParentSpectrum (F q) q))) := by
  let T (q : I → PlanarVagueMeasure) := withParentSpectrum (F q) q
  have hT : Continuous T := by
    apply continuous_pi
    intro i
    cases i with
    | none => exact hF
    | some i => exact continuous_apply i
  let P (n : ℕ) (A : Ω n) := withParentSpectrum (X n A) (Y n A)
  let Q (n : ℕ) (A : Ω n) := T (Y n A)
  have hP n : Measurable (P n) := measurable_withParentSpectrum (hX n) (hY n)
  have hQ n : Measurable (Q n) := hT.measurable.comp (hY n)
  have hObs : Tendsto (fun n ↦ observationLaw (μ n) (hQ n)) atTop (𝓝 (ν.map T)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hLeaves hT
    refine h.congr' (Eventually.of_forall fun n ↦ ?_)
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ n).map (Y n)).map T=(μ n).map (Q n)
    rw [Measure.map_map hT.measurable (hY n)]
    rfl
  apply PlanarVagueMeasure.tendsto_of_jointLaplace
    (innerRegular_probabilityMeasure_map_continuous ν hT hν)
  intro f
  let G := jointLaplaceTestFunction f
  let u (n : ℕ) := ∫ q,G q ∂observationLaw (μ n) (hP n)
  let v (n : ℕ) := ∫ q,G q ∂observationLaw (μ n) (hQ n)
  have hV := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hObs G
  have hV' : Tendsto v atTop (𝓝 (∫ q,G q ∂ν.map T)) := hV
  have hBound n : |u n-v n|≤
      ∫ A,|(laplace (X n A) (f none):ℝ)-(laplace (F (Y n A)) (f none):ℝ)| ∂μ n := by
    change |(∫ q,G q ∂(μ n).map (P n))-(∫ q,G q ∂(μ n).map (Q n))|≤_
    rw [integral_map (hP n).aemeasurable G.continuous.aestronglyMeasurable,
      integral_map (hQ n).aemeasurable G.continuous.aestronglyMeasurable]
    have hIP : Integrable (fun A ↦ G (P n A)) (μ n) :=
      Integrable.of_bound (G.continuous.measurable.comp (hP n)).aestronglyMeasurable ‖G‖
        (ae_of_all _ fun _ ↦ G.norm_coe_le_norm _)
    have hIQ : Integrable (fun A ↦ G (Q n A)) (μ n) :=
      Integrable.of_bound (G.continuous.measurable.comp (hQ n)).aestronglyMeasurable ‖G‖
        (ae_of_all _ fun _ ↦ G.norm_coe_le_norm _)
    rw [← integral_sub hIP hIQ]
    apply abs_integral_le_integral_abs.trans
    have hL (C : Ω n → PlanarVagueMeasure) (hC : Measurable C) :
        Integrable (fun A ↦ (laplace (C A) (f none):ℝ)) (μ n) := by
      apply Integrable.of_bound ((bandPointProcessLaplaceContinuous (f none)).measurable.comp hC).aestronglyMeasurable 1
      apply ae_of_all
      intro A
      change ‖(laplace (C A) (f none):ℝ)‖≤1
      rw [Real.norm_of_nonneg (laplace (C A) (f none)).property.1]
      exact (laplace (C A) (f none)).property.2
    apply integral_mono (hIP.sub hIQ).abs
      ((hL (X n) (hX n)).sub (hL _ (hF.measurable.comp (hY n)))).abs
    intro A
    exact abs_jointLaplace_withParent_sub_le _ _ _ _
  have hD : Tendsto (fun n ↦ u n-v n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp (hGap (f none))).2 ε hε] with n h
    rw [Real.dist_eq,sub_zero]
    exact (hBound n).trans_lt h
  have h := hD.add hV'
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun n ↦ sub_add_cancel (u n) (v n))

theorem tendsto_jointParentAndLeafObservationLaw
    {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (μ n)]
    (X : ∀ n,Ω n → PlanarVagueMeasure) (Y : ∀ n,Ω n → I → PlanarVagueMeasure)
    (hX : ∀ n,Measurable (X n)) (hY : ∀ n,Measurable (Y n))
    (ν : ProbabilityMeasure (I→PlanarVagueMeasure))
    (hν : (ν : Measure (I→PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen)
    (hLeaves : Tendsto (fun n ↦ observationLaw (μ n) (hY n)) atTop (𝓝 ν))
    (hGap : ∀ f : PlanarLaplaceTest,Tendsto (fun n ↦
      ∫ A,|(laplace (X n A) f:ℝ)-(laplace (superpose (Y n A)) f:ℝ)| ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) (measurable_withParentSpectrum (hX n) (hY n)))
      atTop (𝓝 (ν.map withSuperposedSpectrum))  :=
  tendsto_jointAddedSpectrumObservationLaw μ X Y hX hY superpose continuous_superpose ν hν hLeaves hGap

end NHBandPoisson
