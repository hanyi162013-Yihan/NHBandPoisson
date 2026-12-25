module

public import NHBandPoisson.BarycenterCountTilt
public import NHBandPoisson.PoissonIIDConditioned

/-! Conditional on a fixed unfolded count, the limiting paired
barycenter observations consist of that many independent points with
uniform positions in the window and shared uniform block locations. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal ComplexConjugate Classical

namespace NHBandPoisson

def BulkPeriodicBarycenterConditionedLaplaceLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hB : Bornology.IsBounded B,0<volume.real B →
        ∀ fR fL : C(ℂ×ℝ,ℝ),0≤fR → 0≤fL → ∀ m : ℕ,
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let E n := {A : BandMatrix (W n) (L n) | scaledBandWindowCount (s n) (z n) B A=m}
          (∀ᶠ n in atTop,0<(matrixLaw (W n) (L n)).real (E n)) ∧
            Tendsto (fun n ↦ ∫ A,periodicBarycenterLaplace (s n) (z n) B fR fL A
              ∂cond (matrixLaw (W n) (L n)) (E n)) atTop
              (𝓝 ((∫ p,Real.exp (-(fR p+fL p)) ∂boundedWindowBarycenterPositionLaw B hB)^m))

theorem bulkPeriodicBarycenterConditionedLaplaceLimit_of_weightedCount
    (h : BulkPeriodicBarycenterPoissonWeightedCountLimit) : BulkPeriodicBarycenterConditionedLaplaceLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea fR fL hfR hfL m s E
  let Q := boundedWindowBarycenterPoissonSampleLaw B hBb
  let D : Set (PoissonIIDSample (ℂ×ℝ)) := {p | p.1=m}
  let ν := boundedWindowBarycenterPositionLaw B hBb
  let μ n := matrixLaw (W n) (L n)
  let C n := scaledBandWindowCount (W:=W n) (L:=L n) (s n) (z n) B
  let F n := periodicBarycenterLaplace (W:=W n) (L:=L n) (s n) (z n) B fR fL
  let f (p : ℂ×ℝ) := fR p+fL p
  let G := poissonIIDLaplace f
  let r := FinitePlanarPoisson.rate ((volume : Measure ℂ).restrict B)
  have hr : 0<r := by
    change (0:ℝ)<(FinitePlanarPoisson.rate ((volume : Measure ℂ).restrict B):ℝ)
    change 0<(((volume : Measure ℂ).restrict B) univ).toReal
    rwa [Measure.restrict_apply_univ,← measureReal_def]
  have hQ : (0:ℝ)<(Q : Measure (PoissonIIDSample (ℂ×ℝ))).real D := by
    change 0<(poissonIIDLaw r (ν:Measure (ℂ×ℝ))).real {p | p.1=m}
    rw [poissonIIDLaw_real_fst_atom]
    exact poissonMeasure_real_singleton_pos m hr
  have hNum := h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb fR fL hfR hfL m
  change Tendsto (fun n ↦ weightedCountAtom (μ n) (C n) (F n) m) atTop
    (𝓝 (weightedCountAtom (Q:Measure (PoissonIIDSample (ℂ×ℝ))) Prod.fst G m)) at hNum
  have hDen := h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb 0 0 le_rfl le_rfl m
  have hS n : periodicBarycenterLaplace (W:=W n) (L:=L n) (s n) (z n) B
      (0:C(ℂ×ℝ,ℝ)) (0:C(ℂ×ℝ,ℝ))=(fun _ ↦ 1) := by
    funext A
    simp [periodicBarycenterLaplace,periodicBarycenterEnergy]
  have hT : poissonIIDLaplace (fun p : ℂ×ℝ ↦ (0:C(ℂ×ℝ,ℝ)) p+(0:C(ℂ×ℝ,ℝ)) p)=(fun _ ↦ 1) := by
    funext p
    simp [poissonIIDLaplace]
  change Tendsto (fun n ↦ weightedCountAtom (μ n) (C n) (periodicBarycenterLaplace (s n) (z n) B
      (0:C(ℂ×ℝ,ℝ)) (0:C(ℂ×ℝ,ℝ))) m) atTop
    (𝓝 (weightedCountAtom (Q:Measure (PoissonIIDSample (ℂ×ℝ))) Prod.fst
      (poissonIIDLaplace (fun p : ℂ×ℝ ↦ (0:C(ℂ×ℝ,ℝ)) p+(0:C(ℂ×ℝ,ℝ)) p)) m)) at hDen
  simp only [hS,hT,weightedCountAtom,setIntegral_const,smul_eq_mul,mul_one] at hDen
  change Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 ((Q:Measure (PoissonIIDSample (ℂ×ℝ))).real D)) at hDen
  refine ⟨(tendsto_order.mp hDen).1 0 hQ,?_⟩
  have hLim := hNum.div hDen hQ.ne'
  change Tendsto (fun n ↦ weightedCountAtom (μ n) (C n) (F n) m/(μ n).real {A | C n A=m})
    atTop (𝓝 (weightedCountAtom (Q:Measure (PoissonIIDSample (ℂ×ℝ))) Prod.fst G m/
      (Q:Measure (PoissonIIDSample (ℂ×ℝ))).real {p | p.1=m})) at hLim
  simp_rw [← integral_cond_eq_weightedCountAtom_div] at hLim
  have hModel :
      (∫ p,G p ∂cond (Q:Measure (PoissonIIDSample (ℂ×ℝ))) D)=(∫ p,Real.exp (-f p) ∂ν)^m :=
    integral_cond_poissonIIDLaplace r (ν:Measure (ℂ×ℝ)) m hr
      (fR.continuous.add fL.continuous).measurable (fun p ↦ add_nonneg (hfR p) (hfL p))
  rw [hModel] at hLim
  exact hLim

end NHBandPoisson
