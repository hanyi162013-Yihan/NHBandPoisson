module

public import NHBandPoisson.CrossoverBulkJointChartEnergy
public import NHBandPoisson.CrossoverBulkJointQuadraticReference
public import NHBandPoisson.CrossoverBulkNormalizedScalarProbability
public import NHBandPoisson.CrossoverCenterPhysicalDeterminantMeasurable

/-! The moving chart for the product reference retains the normalized
bulk determinant with probability tending to one. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

def crossoverBulkRetainedNormalizedChart {l : ℕ} {Ω : Type*}
    (anchor : Ω→G) (Z : Ω→V[l]) (b : ℝ) : Set ((J[l]→M)×(Ω×(Fin l→X))) :=
  {z | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z z.2.1))=1 ∧
    ∀ i,crossoverBulkPhysicalChartSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1
      (crossoverCenterPhysicalAngularLog (anchor z.2.1) (Z z.2.1)) i≤b}

set_option maxHeartbeats 9000000 in
theorem exists_crossoverBulkNormalizedScalarFactor_joint
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop) (hl₀ : ∀ n,1≤l n)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) ((r n+1:ℕ):ℝ)).PosDef)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (anchor : ∀ n,Ω n→G) (hAnchor : ∀ n,Measurable (anchor n))
    (Z : ∀ n,Ω n→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hClosed : Tendsto (fun n ↦ (ν n).real {x | ginibreOrderedFinProduct
      (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0)) :
    let Y n (x : Ω n) := crossoverCenterPhysicalAngularLog (anchor n x) (Z n x)
    ∀ {B D : ℝ},0≤B → 0≤D →
    (∀ n,Integrable (fun x ↦ ∑ i,‖Y n x i‖^2) (ν n)) →
    (∀ᶠ n in atTop,(∫ x,∑ i,‖Y n x i‖^2 ∂ν n)≤B) →
    (∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,‖Y n x i‖^4) (ν n)) →
    Tendsto (fun n ↦ ∫ x,∑ i,‖Y n x i‖^4 ∂ν n) atTop (𝓝 0) →
    (∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,((Y n x i).trace.re)^2) (ν n) ∧
      (∫ x,∑ i,((Y n x i).trace.re)^2 ∂ν n)≤D) →
    ∀ cCompact : ℂ,
    (∀ e>0,Tendsto (fun n ↦ (ν n).real {z |
      e<‖crossoverBulkPhysicalCompactTrace (a n) (fun _ ↦ 0) (fun _ ↦ 0) (Y n z)
        (fun _ ↦ ginibreSpecialFlatBlocks (k+1)) (fun _ ↦ ginibreSpecialFlatBlocks (k+1))-cCompact‖})
      atTop (𝓝 0)) →
    let W n := ((r n+1:ℕ):ℝ)
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) (k+1))
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let radius (n : ℕ) (z : E n) :=
      crossoverBulkPhysicalChartSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1)
    let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
      (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
    ∃ (b : ℕ→ℝ) (c : ℂ) (H : ℝ), (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0≤H ∧
      let A n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      (∀ n,MeasurableSet (A n)) ∧ Tendsto (fun n ↦ (ρ n).real (A n)ᶜ) atTop (𝓝 0) ∧
      (∀ e>0,Tendsto (fun n ↦ (ρ n).real {z | e<‖(A n).indicator (f n) z-Complex.exp c‖})
        atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop,∀ z∈A n,‖f n z‖≤Real.exp (H*∑ i,(radius n z i)^2)) := by
  intro Y B D hB hD hY₂ hEnergy₂ hY₄ hEnergy₄ hTrace cCompact hCompact W κ μ ρ E radius f
  let K n := Fin (l n)→X
  let Ξ n := Ω n×K n
  let σ n := (ν n).prod (κ n)
  let η n := ginibreScaledWishartLaw (W n) (r n+1) (k+1)
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : J[l n] ↦ η n))
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : ∀ n,IsProbabilityMeasure (σ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (κ n)))
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((μ n).prod (σ n)))
  have hY n : Measurable (Y n) := by
    let g (p : G×V[l n]) := crossoverCenterPhysicalAngularLog p.1 p.2
    have hg : Measurable g := measurable_crossoverCenterPhysicalAngularLog (k:=k) (l:=l n)
    let m (x : Ω n) : G×V[l n] := (anchor n x,Z n x)
    have hm : Measurable m := (hAnchor n).prodMk (hZ n)
    change Measurable (g ∘ m)
    exact hg.comp hm
  let u n (x : Ω n) := ginibreClosedHeightReadout (anchor n x) (crossoverCompactDecodedChartIncrements (Z n x))
  obtain ⟨c,hQ⟩ := exists_tendsto_measureReal_crossoverBulkShiftedScalarQuadratic_joint (k:=k)
    hδ hδ₁ a a₀ ha hA hBulk r l hr hl hl₀ hRatio hK ν Y u hY
    (fun n z i ↦ isHermitian_crossoverCenterPhysicalAngularLog (anchor n z) (Z n z) i)
    hY₂ hB hD hEnergy₂ hTrace cCompact hCompact
  have hRange (n : ℕ) : 0≤‖a n‖^2 ∧ ‖a n‖^2≤1-δ := ⟨sq_nonneg _,by linarith only [hBulk n]⟩
  obtain ⟨hRadius,b,hb,hb₀,hRadiusExit,hError⟩ := exists_crossoverBulkJointChartEnergy (k:=k)
    hδ hδ₁ (fun n ↦ ‖a n‖^2) hRange r l hr hl₀ hRatio hK ν Y hY
    (hEnergy₂.mono fun n hn ↦ ⟨hY₂ n,hn⟩) hY₄ hEnergy₄
  let γ n (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
  let C (n : ℕ) : Set (Ω n) := {z | ginibreOrderedFinProduct (γ n z) = 1}
  let A (n : ℕ) : Set (E n) := {z | z.2.1∈C n ∧ ∀ i,radius n z i≤b n}
  have hC n : MeasurableSet (C n) :=
    ((measurable_ginibreOrderedFinProduct (l n+1)).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))) (measurableSet_singleton 1)
  have hAmeas n : MeasurableSet (A n) := by
    have hEq : A n=((fun z : E n ↦ z.2.1) ⁻¹' C n) ∩ ⋂ i : J[l n],{z | radius n z i≤b n} := by
      ext z
      simp only [A,mem_inter_iff,mem_preimage,mem_iInter,mem_ofPred_eq]
    rw [hEq]
    exact ((measurable_fst.comp measurable_snd) (hC n)).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le (hRadius n i) measurable_const)
  let Exit (n : ℕ) : Set (E n) := (fun z : E n ↦ z.2.1) ⁻¹' (C n)ᶜ
  have hLift : Tendsto (fun n ↦ (ρ n).real (Exit n)) atTop (𝓝 0) := by
    refine hClosed.congr fun n ↦ ?_
    have h₁ := measureReal_preimage_fst_prod_probability (ν n) (κ n) ((C n)ᶜ)
    have h₂ := measureReal_preimage_snd_probability_prod (μ n) (σ n)
      ((Prod.fst : Ξ n→Ω n) ⁻¹' (C n)ᶜ)
    exact (h₂.trans h₁).symm
  have hExit : Tendsto (fun n ↦ (ρ n).real (A n)ᶜ) atTop (𝓝 0) := by
    have hSum : Tendsto (fun n ↦ (ρ n).real (Exit n)+(ρ n).real {z | ∃ i,b n<radius n z i})
        atTop (𝓝 0) := by simpa only [add_zero] using hLift.add hRadiusExit
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun n ↦ (measureReal_mono (s₂:=Exit n∪{z | ∃ i,b n<radius n z i})
          (fun z hz ↦ by
            change ¬(z.2.1∈C n ∧ ∀ i,radius n z i≤b n) at hz
            by_cases hc : z.2.1∈C n
            · right
              have hn : ¬∀ i,radius n z i≤b n := fun h ↦ hz ⟨hc,h⟩
              push Not at hn
              exact hn
            · exact Or.inl hc)
          (measure_ne_top _ _)).trans (measureReal_union_le _ _)) hSum
  have hTube (n : ℕ) (z : E n) (hz : z∈A n) :
      ginibreOrderedFinProduct (γ n z.2.1)=1 ∧
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit (k:=k+1) ∘ ginibreFrameCloseCoordinates (k:=k+1) z.2.2)=1 ∧
      ∀ i,0≤radius n z i ∧ radius n z i≤b n ∧ ‖z.1 i-1‖≤radius n z i ∧
        (‖Y n z.2.1 i‖≤radius n z i ∧ ‖Y n z.2.1 ((finRotate (l n+1)).symm i)‖≤radius n z i) ∧
        ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 ((finRotate (l n+1)).symm i))≤radius n z i ∧
        ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 i)≤radius n z i ∧
        ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 (finRotate (l n+1) i))≤radius n z i := by
    refine ⟨hz.1,ginibreFrameCloseCoordinates_product_eq_one (k:=k+1) z.2.2,fun i ↦ ?_⟩
    obtain ⟨h₀,hS,hY,hPrev,hHere,hNext⟩ :=
      crossoverBulkPhysicalChartSize_bounds (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1) i
    exact ⟨h₀,hz.2 i,hS,hY,hPrev,hHere,hNext⟩
  obtain ⟨_,H,ε,_,hH,hε,hLog⟩ := exists_crossoverBulkNormalizedScalarFactor_log_control (k:=k) hδ
  refine ⟨b,c,H,hb,hb₀,hH,hAmeas,hExit,?_,?_⟩
  · exact tendsto_measureReal_crossoverBulkNormalizedScalarFactor_of_chart hδ ρ l hl a (.of_forall hBulk)
      (fun n (z : E n) ↦ ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (fun n (z : E n) ↦ Z n z.2.1)
      (fun n (z : E n) ↦ anchor n z.2.1) (fun n (z : E n) ↦ z.1) radius b
      (fun n ↦ (hb n).le) hb₀ A hExit c hQ hError (.of_forall hTube)
  · filter_upwards [hb₀.eventually_le_const hε,hl.eventually_ge_atTop 2] with n hSmall hLength z hz
    obtain ⟨hγ,hX,hAll⟩ := hTube n z hz
    exact (hLog (l n) (by omega) (a n) (hBulk n) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2)
      (anchor n z.2.1) (Z n z.2.1) z.1 (radius n z) (hb n).le hSmall
      (fun i ↦ ⟨(hAll i).1,(hAll i).2.1⟩) hγ hX (fun i ↦ (hAll i).2.2.1)
      (fun i ↦ (hAll i).2.2.2.1) (fun i ↦ (hAll i).2.2.2.2.1)
      (fun i ↦ (hAll i).2.2.2.2.2.1) (fun i ↦ (hAll i).2.2.2.2.2.2)).choose_spec.2.2

end NHBandPoisson
