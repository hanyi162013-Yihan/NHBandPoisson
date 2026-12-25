module

public import NHBandPoisson.MarkedPoissonWindowLaw
public import NHBandPoisson.MarkedPoissonAnnulusIndependence
public import NHBandPoisson.LaplaceProductLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Restrictions of the whole marked process to two bounded spectral
windows are independent when the windows intersect in an area-zero set. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal

namespace NHBandPoisson.MarkedPoissonSample

open FiniteBorelObservation

theorem windowObservationAt_eq_boundedWindowObservation {k : ℕ} {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hSub : B⊆ball (0:ℂ) k) (x : State) :
    windowObservationAt k B x=boundedWindowObservation B hBb x := by
  apply isEmbedding_finiteMeasure.injective
  apply FiniteMeasure.toMeasure_injective
  rw [measure_windowObservationAt x hB hSub,measure_boundedWindowObservation x hB hBb]

private theorem integral_product_annuli (k : ℕ)
    (G : ∀ m : Finset.range k,MarkedPoissonAnnulus.State m.val→ℝ)
    (hG : ∀ m,Measurable (G m)) :
    (∫ x,∏ m : Finset.range k,G m (x m.val) ∂law)=
      ∏ m : Finset.range k,∫ p,G m p ∂MarkedPoissonAnnulus.law m.val := by
  let s := Finset.range k
  let V (x : (m : s)→MarkedPoissonAnnulus.State m.val) := ∏ m : s,G m (x m)
  have hV : Measurable V := Finset.univ.measurable_fun_prod fun m _ ↦ (hG m).comp (measurable_pi_apply m)
  change (∫ x,V (s.restrict x) ∂Measure.infinitePi MarkedPoissonAnnulus.law)=_
  rw [integral_restrict_infinitePi MarkedPoissonAnnulus.law (s:=s) hV.aestronglyMeasurable]
  exact integral_fintype_prod_eq_prod G

theorem integral_boundedWindowObservation_laplace_mul_of_areaDisjoint {B D : Set ℂ}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hBb : Bornology.IsBounded B)
    (hDb : Bornology.IsBounded D) (hDis : volume (B∩D)=0) (f g : Test OrientedBarycenterPoint) :
    (∫ x,(laplace (boundedWindowObservation B hBb x) f:ℝ)*(laplace (boundedWindowObservation D hDb x) g:ℝ) ∂law)=
      (∫ x,(laplace (boundedWindowObservation B hBb x) f:ℝ) ∂law)*
        (∫ x,(laplace (boundedWindowObservation D hDb x) g:ℝ) ∂law) := by
  obtain ⟨k,hk⟩ := exists_nat_spectralWindow_bound (hBb.union hDb)
  simp_rw [← windowObservationAt_eq_boundedWindowObservation hB hBb (subset_union_left.trans hk),
    ← windowObservationAt_eq_boundedWindowObservation hD hDb (subset_union_right.trans hk)]
  unfold windowObservationAt
  simp_rw [laplace_finiteSum,← Finset.prod_mul_distrib]
  let G (m : Finset.range k) (p : MarkedPoissonAnnulus.State m.val) :=
    (laplace (MarkedPoissonAnnulus.windowObservation B p) f:ℝ)
  let H (m : Finset.range k) (p : MarkedPoissonAnnulus.State m.val) :=
    (laplace (MarkedPoissonAnnulus.windowObservation D p) g:ℝ)
  have hL (f : Test OrientedBarycenterPoint) : Measurable (fun p : BarycenterObservation ↦ (laplace p f:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable
  have hG m : Measurable (G m) := (hL f).comp (MarkedPoissonAnnulus.measurable_windowObservation m.val hB)
  have hH m : Measurable (H m) := (hL g).comp (MarkedPoissonAnnulus.measurable_windowObservation m.val hD)
  change (∫ x,∏ m : Finset.range k,G m (x m.val)*H m (x m.val) ∂law)=
    (∫ x,∏ m : Finset.range k,G m (x m.val) ∂law)*(∫ x,∏ m : Finset.range k,H m (x m.val) ∂law)
  rw [integral_product_annuli k (fun m p ↦ G m p*H m p) (fun m ↦ (hG m).mul (hH m)),
    integral_product_annuli k G hG,integral_product_annuli k H hH,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m _
  exact MarkedPoissonAnnulus.integral_windowObservation_laplace_mul_of_areaDisjoint m.val hB hD hDis f g

theorem boundedWindowBarycenterPoissonObservationLaw_prod_innerRegular
    (B D : Set ℂ) (hBb : Bornology.IsBounded B) (hDb : Bornology.IsBounded D) :
    ((boundedWindowBarycenterPoissonObservationLaw B hBb).prod
      (boundedWindowBarycenterPoissonObservationLaw D hDb):Measure (BarycenterObservation×BarycenterObservation)).InnerRegularWRT IsCompact IsOpen := by
  let P := (boundedWindowBarycenterPoissonSampleLaw B hBb).prod (boundedWindowBarycenterPoissonSampleLaw D hDb)
  have hC : Continuous (Prod.map barycenterPoissonObservation barycenterPoissonObservation) :=
    continuous_barycenterPoissonObservation.prodMap continuous_barycenterPoissonObservation
  have he : (boundedWindowBarycenterPoissonObservationLaw B hBb).prod
        (boundedWindowBarycenterPoissonObservationLaw D hDb)=P.map (Prod.map barycenterPoissonObservation
          barycenterPoissonObservation) :=
    ProbabilityMeasure.map_prod_map _ _ continuous_barycenterPoissonObservation.measurable
      continuous_barycenterPoissonObservation.measurable
  rw [he]
  exact innerRegular_probabilityMeasure_map_continuous P hC (innerRegularWRT_isCompact_isOpen _)

set_option maxHeartbeats 1200000 in
theorem boundedWindowObservationPairLaw_eq_prod_of_areaDisjoint {B D : Set ℂ}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hBb : Bornology.IsBounded B)
    (hDb : Bornology.IsBounded D) (hDis : volume (B∩D)=0) :
    observationLaw law ((measurable_boundedWindowObservation hB hBb).prodMk
      (measurable_boundedWindowObservation hD hDb))=
        (boundedWindowBarycenterPoissonObservationLaw B hBb).prod
          (boundedWindowBarycenterPoissonObservationLaw D hDb) := by
  let X := BarycenterObservation
  let P := observationLaw law ((measurable_boundedWindowObservation hB hBb).prodMk
    (measurable_boundedWindowObservation hD hDb))
  let Q := (boundedWindowBarycenterPoissonObservationLaw B hBb).prod
    (boundedWindowBarycenterPoissonObservationLaw D hDb)
  have hEmb : Topology.IsEmbedding (laplace (X:=OrientedBarycenterPoint)) := isEmbedding_laplace
  have hI := boundedWindowBarycenterPoissonObservationLaw_prod_innerRegular B D hBb hDb
  have hP : Tendsto (fun _ : ℕ ↦ P) atTop (𝓝 Q) := by
    apply tendsto_of_productLaplace laplace hEmb laplace_zero laplace_add hI
    intro f
    have hCont : Continuous (fun p : BarycenterObservation×BarycenterObservation ↦
        (productLaplace laplace p f:ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply f).comp
        (isEmbedding_productLaplace laplace hEmb laplace_zero).continuous)
    have hT {E : Set ℂ} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E)
        (g : Test OrientedBarycenterPoint) :
        (∫ x,(laplace (boundedWindowObservation E hEb x) g:ℝ) ∂law)=
          ∫ p,(laplace p g:ℝ) ∂boundedWindowBarycenterPoissonObservationLaw E hEb := by
      rw [← boundedWindowObservationLaw_eq hE hEb]
      have hg : Continuous (fun p : BarycenterObservation ↦ (laplace p g:ℝ)) :=
        continuous_subtype_val.comp ((continuous_apply g).comp continuous_laplace)
      exact (integral_map (measurable_boundedWindowObservation hE hEb).aemeasurable hg.aestronglyMeasurable).symm
    have he : (∫ p,(productLaplace laplace p f:ℝ) ∂P)=(∫ p,(productLaplace laplace p f:ℝ) ∂Q) := by
      change (∫ p,(productLaplace laplace p f:ℝ) ∂law.map (fun x ↦
        (boundedWindowObservation B hBb x,boundedWindowObservation D hDb x)))=_
      rw [integral_map (μ:=law) ((measurable_boundedWindowObservation hB hBb).prodMk
        (measurable_boundedWindowObservation hD hDb)).aemeasurable hCont.aestronglyMeasurable]
      change (∫ x,(laplace (boundedWindowObservation B hBb x) f.1:ℝ)*
        (laplace (boundedWindowObservation D hDb x) f.2:ℝ) ∂law)=
          ∫ p,(laplace p.1 f.1:ℝ)*(laplace p.2 f.2:ℝ) ∂
            ((boundedWindowBarycenterPoissonObservationLaw B hBb:Measure X).prod
              (boundedWindowBarycenterPoissonObservationLaw D hDb:Measure X))
      rw [integral_boundedWindowObservation_laplace_mul_of_areaDisjoint hB hD hBb hDb hDis,
        hT hB hBb,hT hD hDb]
      exact (integral_prod_mul (μ:=(boundedWindowBarycenterPoissonObservationLaw B hBb:Measure X))
        (ν:=(boundedWindowBarycenterPoissonObservationLaw D hDb:Measure X))
        (fun p : X ↦ (laplace p f.1:ℝ)) (fun p : X ↦ (laplace p f.2:ℝ))).symm
    rw [he]
    exact tendsto_const_nhds
  have : TopologicalSpace.PseudoMetrizableSpace X := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (X×X) := TopologicalSpace.pseudoMetrizableSpace_prod
  exact tendsto_nhds_unique tendsto_const_nhds hP

end NHBandPoisson.MarkedPoissonSample
