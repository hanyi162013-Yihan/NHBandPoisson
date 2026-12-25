module

public import NHBandPoisson.CrossoverCenterRetainedPinDensity
public import NHBandPoisson.CrossoverSpatialDividedResponse

/-! Weighted integration of the retained pin can use the product of
the true frame, strict entries, tilted Wishart field, and heat bridge. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "Ω[" k "," l "]" => (J[l]→G[k])
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × Ω[k,l]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "P[" k "," l "]" => X[k,l] × (FlagLowerEntry (k+1)→ℂ)

theorem crossoverCenterRetainedOrdinaryDensity_lt_top (k l W : ℕ) (R b : ℝ)
    (p : S[k,l] × Ω[k,l]) : crossoverCenterRetainedOrdinaryDensity k l W R b p<⊤ := by
  refine (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) ?_).lt_top
  by_cases h : ginibreCyclicHeightIncrements p.2∈crossoverCenterPhysicalAngularChart k l R b
  · rw [indicator_of_mem h]; exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top

set_option maxHeartbeats 9500000 in
theorem CrossoverCenterAngularChart.exists_integral_retainedPinReference
    {k : ℕ} {l W : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {RMax : ℝ} (hMax : 0<RMax) :
    ∃ R b₀ : ℝ, 0<R ∧ R≤RMax ∧ 0<b₀ ∧ b₀≤δ ∧
    ∀ b,0<b → b≤b₀ →
    ∀ᶠ n in atTop,
      let t := 3/(2*(W n:ℝ))
      let A := complexUnitaryHaar F[k]
      let ν := (ginibreSpectralHeatBridge (k+1) t (l n)).withDensity
        (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u))
      let ρ := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let σ := crossoverSpatialFrameStrictMeasure k (l n) (W n)
      let μ := crossoverSpatialFullRadialAngularMeasure k (l n) (W n)
      let θ := crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)
      let read (p : C[k,l n]) := (crossoverSpatialRadialRead k (l n) p.1,p.2)
      let F (p : S[k,l n] × (G[k]×Ω[k,l n])) :=
        (p.1,ginibreClosedHeightReadout p.2.1 (crossoverCompactDecodedChartIncrements (Z n p.2.2)))
      let d := crossoverCenterRetainedOrdinaryDensity k (l n) (W n) R b
      MeasurableSet (crossoverCenterPhysicalAngularChart k (l n) R b) ∧
      (∀ᵐ u ∂ν,crossoverCompactDecodedChartIncrements (Z n u)∈crossoverCenterPhysicalAngularChart k (l n) R b) ∧
      Measurable d ∧
      ∀ f : P[k,l n] × (S[k,l n]×Ω[k,l n]) → ℂ, Measurable f →
        ((∫ z, (d (read z.2)).toReal • f (z.1,read z.2) ∂σ.prod μ) =
          θ.toReal • ∫ z, f (z.1,F z.2) ∂σ.prod (ρ.prod (A.prod ν))) ∧
        (θ.toReal≠0 → Integrable (fun z ↦ (d (read z.2)).toReal • f (z.1,read z.2)) (σ.prod μ) →
          Integrable (fun z ↦ f (z.1,F z.2)) (σ.prod (ρ.prod (A.prod ν)))) := by
  obtain ⟨R,b₀,hR,hRMax,hb₀,hbδ,H⟩ := h.exists_retainedOrdinaryMeasure hδ hζ hZ hW hWidth hMax
  refine ⟨R,b₀,hR,hRMax,hb₀,hbδ,?_⟩
  intro b hb hbb
  filter_upwards [H b hb hbb] with n hn
  intro t A ν ρ σ μ θ read F d
  obtain ⟨hChart,hSupp,hd,hMeasure⟩ := hn
  refine ⟨hChart,?_,hd,?_⟩
  · simpa only [ginibreProductExponential_eq_crossoverCompactDecodedChartIncrements] using hSupp
  · intro f hf
    have hRead : Measurable read := ((continuous_crossoverSpatialRadialRead k (l n)).measurable.comp
      measurable_fst).prodMk measurable_snd
    let T := Prod.map (id : P[k,l n]→P[k,l n]) read
    have hT : Measurable T := measurable_id.prodMap hRead
    have hMap : (σ.prod μ).map T = σ.prod (μ.map read) := by
      rw [← Measure.map_id (μ:=σ),Measure.map_prod_map σ μ measurable_id hRead,Measure.map_id]
    have ht : 0<t := by unfold t; positivity [hW n]
    let ν₀ := ginibreSpectralHeatBridge (k+1) t (l n)
    let : IsProbabilityMeasure ν₀ := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) ht (l n)
    let : SFinite ν := Measure.withDensity.instSFinite (μ:=ν₀)
    let : SFinite (A.prod ν) := by infer_instance
    let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
      isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
    let : SFinite ρ := by unfold ρ; infer_instance
    let : SFinite (ρ.prod (A.prod ν)) := Measure.prod.instSFinite
    have hF : Measurable F := by
      let e (p : S[k,l n] × (G[k]×Ω[k,l n])) :=
        (p.2.1,crossoverCompactDecodedChartIncrements (Z n p.2.2))
      have he : Measurable e := (measurable_fst.comp measurable_snd).prodMk
        ((measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)).comp (measurable_snd.comp measurable_snd))
      exact measurable_fst.prodMk ((measurable_ginibreClosedHeightReadout (l n)).comp he)
    change (μ.map read).withDensity d=θ • (ρ.prod (A.prod ν)).map F at hMeasure
    have hFMap : σ.prod ((ρ.prod (A.prod ν)).map F) =
        (σ.prod (ρ.prod (A.prod ν))).map (Prod.map id F) := by
      calc
        _ = (σ.map id).prod ((ρ.prod (A.prod ν)).map F) := by rw [Measure.map_id]
        _ = _ := Measure.map_prod_map σ (ρ.prod (A.prod ν)) measurable_id hF
    let w (p : P[k,l n]×(S[k,l n]×Ω[k,l n])) := d p.2
    have hw : Measurable w := hd.comp measurable_snd
    have hWFin : ∀ᵐ p ∂σ.prod (μ.map read), w p<⊤ := ae_of_all _ fun p ↦
      crossoverCenterRetainedOrdinaryDensity_lt_top k (l n) (W n) R b p.2
    let g (p : P[k,l n]×(S[k,l n]×Ω[k,l n])) := (w p).toReal • f p
    have hg : Measurable g := hw.ennreal_toReal.smul hf
    let m := σ.prod (ρ.prod (A.prod ν))
    let V := Prod.map (id : P[k,l n]→P[k,l n]) F
    have hV : Measurable V := measurable_id.prodMap hF
    have hDensity : ((σ.prod μ).map T).withDensity w = θ • m.map V := by
      rw [hMap,← prod_withDensity_right hd,hMeasure,Measure.prod_smul_right,hFMap]
    constructor
    · calc
        _ = ∫ p,g p ∂(σ.prod μ).map T := (integral_map hT.aemeasurable hg.aestronglyMeasurable).symm
        _ = ∫ p,f p ∂((σ.prod μ).map T).withDensity w := by
          rw [integral_withDensity_eq_integral_toReal_smul hw (hMap.symm ▸ hWFin)]
        _ = θ.toReal • ∫ p,f p ∂m.map V := by rw [hDensity,integral_smul_measure]
        _ = _ := congrArg (θ.toReal • ·) (integral_map hV.aemeasurable hf.aestronglyMeasurable)
    · intro hθ hInt
      have hθ₀ : θ≠0 := fun e ↦ hθ (e.symm ▸ ENNReal.toReal_zero)
      have hθF : θ≠⊤ := fun e ↦ hθ (e.symm ▸ ENNReal.toReal_top)
      have hInt₀ : Integrable g ((σ.prod μ).map T) :=
        (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).mpr hInt
      have hInt₁ : Integrable f (((σ.prod μ).map T).withDensity w) :=
        (integrable_withDensity_iff_integrable_smul' hw (hMap.symm ▸ hWFin)).mpr hInt₀
      rw [hDensity] at hInt₁
      have hInt₂ : Integrable f (m.map V) := (integrable_smul_measure hθ₀ hθF).mp hInt₁
      exact hInt₂.comp_measurable hV

end NHBandPoisson
