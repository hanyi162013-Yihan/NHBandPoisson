module

public import NHBandPoisson.CrossoverCenterPhysicalDeterminantMeasurable
public import NHBandPoisson.CrossoverQuadraticReadoutProductProbability

/-! The determinant limit survives the positive return density and
holds on the normalized quadratic array reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Pair[" l "," k "]" => X[k,l]×(J[l]→HermitianMatrixCoordinates (k+1))

set_option maxHeartbeats 6200000 in
theorem tendsto_crossoverCenterQuadraticReference_readout_event_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤)
    (E : ∀ n,Set (Ω n×X[k,l n])) (hE : ∀ n,MeasurableSet (E n)) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    let P n : Measure U[k,l n] := (crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize
    let F n : Ω n×Pair[l n,k]→Ω n×X[k,l n] := Prod.map id Prod.fst
    Tendsto (fun n ↦ ((ν n).prod (ρ n)).real ((F n) ⁻¹' E n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ((ν n).prod (P n)) ((Prod.map id ginibreFrameQuadraticReadout) ⁻¹' E n)) atTop (𝓝 0) := by
  intro ρ P F hTail
  let μ n := (ν n).prod (ρ n)
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ isProbabilityMeasure_crossoverHierarchicalFrameCoupling
    (l n) 0 (W n)
    (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) (hW n) (l n)).1
    (k+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
  let : ∀ n,IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure ((crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize : Measure U[k,l n]))
  have hF (n : ℕ) : Measurable (F n) := measurable_id.prodMap measurable_fst
  have hTail' : Tendsto (fun n ↦ (μ n) ((F n) ⁻¹' E n)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hTail
    rw [ENNReal.ofReal_zero] at h
    refine (show Tendsto (fun n ↦ ENNReal.ofReal ((μ n).real ((F n) ⁻¹' E n))) atTop (𝓝 0) from h).congr ?_
    exact fun n ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  let K n := (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1)
    le_rfl zero_lt_one (by norm_num) (hW n) (l n)).1
  let H n := ginibreFrameHierarchicalLaw (l n) 0 (W n) (K n) (k+1)
  have hMap (n : ℕ) : (μ n).map (F n)=(ν n).prod (H n) := by
    change ((ν n).prod (ρ n)).map (Prod.map id Prod.fst)=(ν n).prod (H n)
    rw [← Measure.map_prod_map (ν n) (ρ n) measurable_id measurable_fst,Measure.map_id,
      map_fst_crossoverHierarchicalFrameCoupling (l n) 0 (W n) (K n) (k+1)]
  have hHier : Tendsto (fun n ↦ ((ν n).prod (H n)) (E n)) atTop (𝓝 0) := by
    refine hTail'.congr fun n ↦ ?_
    rw [← hMap n,Measure.map_apply (hF n) (hE n)]
  have hQuad := tendsto_crossoverNormalizedQuadraticReadoutLaw_prod_event_zero ν (fun _ ↦ 0)
    (q₀:=0) (δ:=1) (τ:=τ) le_rfl zero_lt_one zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l hl W hW hτ hRatio k hFin E hE hHier
  refine hQuad.congr fun n ↦ ?_
  let R : U[k,l n]→X[k,l n] := ginibreFrameQuadraticReadout
  have hR : Measurable R := measurable_ginibreFrameQuadraticReadout
  change ((ν n).prod ((P n).map R)) (E n) =
    ((ν n).prod (P n)) ((Prod.map id R) ⁻¹' E n)
  have hMap' : ((ν n).prod (P n)).map (Prod.map id R)=
      (ν n).prod ((P n).map R) := by
    rw [← Measure.map_prod_map (ν n) (P n) measurable_id hR,Measure.map_id]
  rw [← hMap',Measure.map_apply (measurable_id.prodMap hR) (hE n)]

set_option maxHeartbeats 7200000 in
theorem tendsto_crossoverCenterPhysicalEdgeRatioPhaseRemoved_quadratic
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤)
    (Z : ∀ n,Ω n→V[k,l n]) (hZ : ∀ n,Measurable (Z n))
    (hClosed : Tendsto (fun n ↦ (ν n).real
      {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))≠1}) atTop (𝓝 0))
    (c : ℂ) (e : ℝ) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    let P n : Measure U[k,l n] := (crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize
    let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
    (Tendsto (fun n ↦ ((ν n).prod (ρ n)).real {z : Ω n×Pair[l n,k] |
      ∃ hZ₁ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
        e<‖crossoverCenterPhysicalEdgeRatio (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-
          (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
            (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ₁))*c‖}) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ((ν n).prod (P n)) {z : Ω n×U[k,l n] |
      e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout z.2)) (Y n z.1)-c‖}) atTop (𝓝 0) := by
  intro ρ P Y hSigned
  let μ n := (ν n).prod (ρ n)
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ isProbabilityMeasure_crossoverHierarchicalFrameCoupling
    (l n) 0 (W n)
    (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) (hW n) (l n)).1
    (k+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
  let : ∀ n,IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure ((crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize : Measure U[k,l n]))
  let Q n (z : Ω n×X[k,l n]) :=
    (ginibreFrameCloseCoordinates z.2,Y n z.1)
  let D n := (fun z ↦ crossoverCenterPhysicalEdgeRatioPhaseRemoved z.1 z.2) ∘ Q n
  let E n : Set (Ω n×X[k,l n]) := {z | e<‖D n z-c‖}
  let F n : Ω n×Pair[l n,k]→Ω n×X[k,l n] := Prod.map id Prod.fst
  have hE (n : ℕ) : MeasurableSet (E n) := by
    have hQc : Measurable (Q n) := (measurable_ginibreFrameCloseCoordinates.comp measurable_snd).prodMk
      ((measurable_crossoverCenterAngularChartMatrix (hZ n)).comp measurable_fst)
    have hD : Measurable (D n) := (measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)).comp hQc
    exact measurableSet_lt measurable_const (hD.sub_const c).norm
  have hTail : Tendsto (fun n ↦ (μ n).real ((F n) ⁻¹' E n)) atTop (𝓝 0) := by
    let A n : Set (Ω n) := {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))≠1}
    let B n : Set (Ω n×Pair[l n,k]) := {z |
      ∃ hZ₁ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
        e<‖crossoverCenterPhysicalEdgeRatio (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-
          (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
            (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ₁))*c‖}
    have hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 0) := hSigned
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using hClosed.add hB)
    have hSub : (F n) ⁻¹' E n⊆((A n)×ˢuniv)∪B n := by
      intro z hz
      by_cases h : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1
      · have hz' : e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-c‖ := hz
        rw [norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_sub_on_closed _ _ h c] at hz'
        exact Or.inr ⟨h,hz'⟩
      · exact Or.inl ⟨h,mem_univ _⟩
    refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans_eq ?_)
    change (((ν n).prod (ρ n)).real ((A n)×ˢuniv))+(μ n).real (B n)=_
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  exact tendsto_crossoverCenterQuadraticReference_readout_event_zero ν k l hl W hW hτ hRatio
    hFin E hE hTail

set_option maxHeartbeats 4500000 in
theorem tendsto_crossoverCenterPhysicalEdgeRatioPhaseRemoved_left_quadratic
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤)
    (Z : ∀ n,Ω n→V[k,l n]) (hZ : ∀ n,Measurable (Z n))
    (a : ∀ n,Ω n→G[k]) (ha : ∀ n,Measurable (a n)) (c : ℂ) (e : ℝ) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    let P n : Measure U[k,l n] := (crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize
    let Y n (ω : Ω n) := crossoverCenterPhysicalAngularLog (a n ω) (Z n ω)
    Tendsto (fun n ↦ ((ν n).prod (ρ n)).real {z : Ω n×Pair[l n,k] |
      e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-c‖})
      atTop (𝓝 0) →
    Tendsto (fun n ↦ ((ν n).prod (P n)) {z : Ω n×U[k,l n] |
      e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout z.2)) (Y n z.1)-c‖}) atTop (𝓝 0) := by
  intro ρ P Y hLeft
  let E n : Set (Ω n×X[k,l n]) := {z |
    e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (ginibreFrameCloseCoordinates z.2) (Y n z.1)-c‖}
  have hY (n : ℕ) : Measurable (Y n) := by
    let p (ω : Ω n) : G[k]×V[k,l n] := (a n ω,Z n ω)
    let F (z : G[k]×V[k,l n]) := @crossoverCenterPhysicalAngularLog k (l n) z.1 z.2
    have hp : Measurable p := (ha n).prodMk (hZ n)
    have hF : Measurable F := @measurable_crossoverCenterPhysicalAngularLog k (l n)
    have H : Measurable (F ∘ p) := hF.comp hp
    change Measurable (F ∘ p)
    exact H
  have hE (n : ℕ) : MeasurableSet (E n) := by
    have hM := (measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)).comp
      ((measurable_ginibreFrameCloseCoordinates.comp measurable_snd).prodMk ((hY n).comp measurable_fst))
    exact measurableSet_lt measurable_const (hM.sub_const c).norm
  exact tendsto_crossoverCenterQuadraticReference_readout_event_zero ν k l hl W hW hτ hRatio hFin E hE hLeft

end NHBandPoisson
