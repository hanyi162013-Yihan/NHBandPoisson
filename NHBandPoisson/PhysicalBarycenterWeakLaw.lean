module

public import NHBandPoisson.PhysicalBarycenterFiniteObservation
public import NHBandPoisson.WeakObservationLawStability
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! The paired orientation-tagged counting measures converge weakly
in bounded Borel windows, before and after fixing the total count. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace NHBandPoisson

open FiniteBorelObservation

def boundedWindowBarycenterPoissonObservationLaw (B : Set ℂ) (hBb : Bornology.IsBounded B) :
    ProbabilityMeasure BarycenterObservation :=
  observationLaw (boundedWindowBarycenterPoissonSampleLaw B hBb : Measure (PoissonIIDSample (ℂ×ℝ)))
    continuous_barycenterPoissonObservation.measurable

theorem boundedWindowBarycenterPoissonObservationLaw_innerRegular (B : Set ℂ) (hBb : Bornology.IsBounded B) :
    (boundedWindowBarycenterPoissonObservationLaw B hBb : Measure BarycenterObservation).InnerRegularWRT
      IsCompact IsOpen :=
  innerRegular_probabilityMeasure_map_continuous (boundedWindowBarycenterPoissonSampleLaw B hBb)
    continuous_barycenterPoissonObservation (innerRegularWRT_isCompact_isOpen _)

def BulkPeriodicBarycenterWeakLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,∀ hB : MeasurableSet B,∀ hBb : Bornology.IsBounded B,
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
          (measurable_periodicBarycenterObservation (s n) (z n) hB)) atTop
          (𝓝 (boundedWindowBarycenterPoissonObservationLaw B hBb))

theorem bulkPeriodicBarycenterWeakLawLimit_of_laplace
    (h : BulkPeriodicBarycenterPoissonSampleLaplaceLimit) : BulkPeriodicBarycenterWeakLawLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb s
  let A n := periodicBarycenterObservation (W:=W n) (L:=L n) (s n) (z n) B
  let M n := matrixLaw (W n) (L n)
  let G := barycenterPoissonObservation
  let Q := boundedWindowBarycenterPoissonSampleLaw B hBb
  have hm n : Measurable (A n) := measurable_periodicBarycenterObservation (s n) (z n) hB
  have hg : Measurable G := continuous_barycenterPoissonObservation.measurable
  change Tendsto (fun n ↦ observationLaw (M n) (hm n)) atTop (𝓝 (observationLaw (Q:Measure _) hg))
  apply tendsto_of_laplace (boundedWindowBarycenterPoissonObservationLaw_innerRegular B hBb)
  intro f
  let fR := barycenterLaplaceSection f false
  let fL := barycenterLaplaceSection f true
  have hF : Measurable (fun p : BarycenterObservation ↦ (laplace p f:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable
  have hS n : (∫ p,(laplace p f:ℝ) ∂observationLaw (M n) (hm n))=
      ∫ a,periodicBarycenterLaplace (s n) (z n) B fR fL a ∂M n := by
    change (∫ p,(laplace p f:ℝ) ∂(M n).map (A n))=_
    rw [integral_map (μ:=M n) (hm n).aemeasurable hF.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun a ↦ laplace_periodicBarycenterObservation (s n) (z n) B a f)
  have hT : (∫ p,(laplace p f:ℝ) ∂observationLaw (Q:Measure _) hg)=
      ∫ a,poissonIIDLaplace (fun p ↦ fR p+fL p) a ∂Q := by
    change (∫ p,(laplace p f:ℝ) ∂(Q:Measure _).map G)=_
    rw [integral_map (μ:=(Q:Measure _)) hg.aemeasurable hF.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun a ↦ laplace_barycenterPoissonObservation a f)
  change Tendsto (fun n ↦ ∫ p,(laplace p f:ℝ) ∂observationLaw (M n) (hm n)) atTop
    (𝓝 (∫ p,(laplace p f:ℝ) ∂observationLaw (Q:Measure _) hg))
  simp_rw [hS,hT]
  exact h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb fR fL
    (barycenterLaplaceSection_nonneg f false) (barycenterLaplaceSection_nonneg f true)

def boundedWindowBarycenterFixedCountLaw (B : Set ℂ) (hBb : Bornology.IsBounded B) (m : ℕ) :
    ProbabilityMeasure BarycenterObservation :=
  observationLaw (Measure.infinitePi (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb : Measure (ℂ×ℝ))))
    (continuous_barycenterPoissonObservation.comp (continuous_const.prodMk continuous_id) :
      Continuous (fun x ↦ barycenterPoissonObservation (m,x))).measurable

theorem boundedWindowBarycenterFixedCountLaw_innerRegular (B : Set ℂ) (hBb : Bornology.IsBounded B) (m : ℕ) :
    (boundedWindowBarycenterFixedCountLaw B hBb m : Measure BarycenterObservation).InnerRegularWRT
      IsCompact IsOpen := by
  let μ : ProbabilityMeasure (ℕ→ℂ×ℝ) := ⟨Measure.infinitePi
    (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb : Measure (ℂ×ℝ))),inferInstance⟩
  exact innerRegular_probabilityMeasure_map_continuous μ
    (continuous_barycenterPoissonObservation.comp (continuous_const.prodMk continuous_id) :
      Continuous (fun x ↦ barycenterPoissonObservation (m,x)))
    (innerRegularWRT_isCompact_isOpen _)

def BulkPeriodicBarycenterConditionedWeakLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,∀ hB : MeasurableSet B,∀ hBb : Bornology.IsBounded B,0<volume.real B → ∀ m : ℕ,
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        let E n := {A : BandMatrix (W n) (L n) | scaledBandWindowCount (s n) (z n) B A=m}
        Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
          (measurable_periodicBarycenterObservation (s n) (z n) hB) (E n)) atTop
          (𝓝 (boundedWindowBarycenterFixedCountLaw B hBb m))

theorem bulkPeriodicBarycenterConditionedWeakLawLimit_of_laplace
    (h : BulkPeriodicBarycenterConditionedLaplaceLimit) : BulkPeriodicBarycenterConditionedWeakLawLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m s E
  let A n := periodicBarycenterObservation (W:=W n) (L:=L n) (s n) (z n) B
  let M n := matrixLaw (W n) (L n)
  let ν := boundedWindowBarycenterPositionLaw B hBb
  let S := Measure.infinitePi (fun _ : ℕ ↦ (ν:Measure (ℂ×ℝ)))
  let G (x : ℕ→ℂ×ℝ) := barycenterPoissonObservation (m,x)
  have hm n : Measurable (A n) := measurable_periodicBarycenterObservation (s n) (z n) hB
  have hg : Measurable G := (continuous_barycenterPoissonObservation.comp
    (continuous_const.prodMk continuous_id)).measurable
  change Tendsto (fun n ↦ conditionedObservationLaw (M n) (hm n) (E n)) atTop
    (𝓝 (observationLaw S hg))
  apply tendsto_of_laplace (boundedWindowBarycenterFixedCountLaw_innerRegular B hBb m)
  intro f
  let fR := barycenterLaplaceSection f false
  let fL := barycenterLaplaceSection f true
  have hF : Measurable (fun p : BarycenterObservation ↦ (laplace p f:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable
  obtain ⟨hPos,hLim⟩ := h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea fR fL
    (barycenterLaplaceSection_nonneg f false) (barycenterLaplaceSection_nonneg f true) m
  have hT : (∫ p,(laplace p f:ℝ) ∂observationLaw S hg)=
      (∫ p,Real.exp (-(fR p+fL p)) ∂ν)^m := by
    change (∫ p,(laplace p f:ℝ) ∂S.map G)=_
    have hM : Measurable (fun p : ℂ×ℝ ↦ fR p+fL p) := (fR.continuous.add fL.continuous).measurable
    rw [integral_map (μ:=S) hg.aemeasurable hF.aestronglyMeasurable,
      ← integral_fixedSizeIIDLaplace (ν:Measure _) m hM]
    exact integral_congr_ae (ae_of_all _ fun x ↦ laplace_barycenterPoissonObservation (m,x) f)
  change Tendsto (fun n ↦ ∫ p,(laplace p f:ℝ) ∂conditionedObservationLaw (M n) (hm n) (E n))
    atTop (𝓝 (∫ p,(laplace p f:ℝ) ∂observationLaw S hg))
  rw [hT]
  change Tendsto (fun n ↦ ∫ a,periodicBarycenterLaplace (s n) (z n) B fR fL a ∂cond (M n) (E n))
    atTop (𝓝 ((∫ p,Real.exp (-(fR p+fL p)) ∂ν)^m)) at hLim
  apply hLim.congr'
  filter_upwards [hPos] with n hn
  change 0<(M n).real (E n) at hn
  have hn₀ : (M n) (E n)≠0 := fun hn' ↦ hn.ne' (by rw [measureReal_def,hn',ENNReal.toReal_zero])
  rw [conditionedObservationLaw_toMeasure_of_ne_zero (M n) (hm n) hn₀,
    integral_map (μ:=cond (M n) (E n)) (hm n).aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (laplace_periodicBarycenterObservation (s n) (z n) B a f).symm)

end NHBandPoisson
