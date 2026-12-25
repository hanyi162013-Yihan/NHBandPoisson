module

public import NHBandPoisson.CrossoverBulkHeatScalarWeightedLimit
public import NHBandPoisson.CrossoverBulkScalarFactorRadialWeightedLimit
public import NHBandPoisson.CrossoverBulkScalarPhaseReadout

/-! Bounded tests on the compact and positive paths retain the exact
angular phase and pick up the independent radial Gaussian scalar. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

set_option maxHeartbeats 13000000 in
theorem exists_crossoverBulkHeatScalarFactor_phase_tests
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let t n := crossoverBulkCompactHeatStep (W n) (‖a n‖^2)
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n:ℝ)).PosDef)
      (anchor : ∀ n,Ω n→G), (∀ n,Measurable (anchor n)) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ) (c : ℂ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ εP,0<εP → εP≤ε₀ →
      let B n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (‖a n‖^2) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (‖a n‖^2) (W n:ℝ)
      let σ n := ((ν n).withDensity (w n)).prod ((κ n).withDensity (p n))
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
      let φ (n : ℕ) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase (anchor n x) (Z n x))
      (∀ n,Measurable (w n)) ∧
      (∃ D≥(0:ℝ),∀ᶠ n in atTop,Integrable (fun x ↦ ((w n x).toReal)^2) (ν n) ∧
        (∫ x,((w n x).toReal)^2 ∂ν n)≤D) ∧
      (∀ n,MeasurableSet (B n)) ∧
      (∃ C R : ℝ≥0∞, C≠⊤ ∧ R≠⊤ ∧ ∀ᶠ n in atTop,
        ((μ n).withDensity (g n)) univ*((ν n).withDensity (w n)) univ≤C ∧
        ((ρ n).withDensity (d n)) univ≤R) ∧
      (∀ᶠ n in atTop,((ρ n).withDensity (d n)) univ≠⊤ ∧
        Integrable (fun z ↦ (B n).indicator (f n) z-Complex.exp c) ((ρ n).withDensity (d n))) ∧
      Tendsto (fun n ↦ ∫ z,‖(B n).indicator (f n) z-Complex.exp c‖ ∂(ρ n).withDensity (d n))
        atTop (𝓝 0) ∧
      ∀ (ψ : ∀ n,Ω n×(Fin (l n)→X)→ℂ), (∀ n,Measurable (ψ n)) →
      ∀ P : ℝ,(∀ n z,‖ψ n z‖≤P) → ∀ cTest : ℂ,
      Tendsto (fun n ↦ ∫ z,ψ n z*φ n z.1 ∂σ n) atTop (𝓝 cTest) →
      Tendsto (fun n ↦ ∫ z,ψ n z.2*φ n z.2.1*(B n).indicator (f n) z ∂(ρ n).withDensity (d n)) atTop
        (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*cTest)) := by
  intro l W t Ω ν μ hK anchor hAnchor κ ρ c₀
  obtain ⟨ε,ε₀,ζ,Z,b,c,hε,hε₀,hζ,hZ,hChart,hb,hb₀,hLimit⟩ :=
    exists_crossoverBulkHeatScalarFactor_weighted_limit_with_integrable (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hRatio hK anchor hAnchor
  refine ⟨ε,ε₀,ζ,Z,b,c,hε,hε₀,hζ,hZ,hChart,hb,hb₀,?_⟩
  intro εP hεP hCut B E g w p σ d f φ
  obtain ⟨hw,hW₂,hChartMeas,hBound,hI,hMean⟩ := hLimit εP hεP hCut
  refine ⟨hw,hW₂,hChartMeas,hBound,hI,hMean,?_⟩
  intro ψ hψ P hBound cTest hTest
  let η n := ginibreScaledWishartLaw (W n) (W n) (k+1)
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : J[l n] ↦ η n)))
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  have hW₀ n : 0<W n := Nat.succ_pos _
  have hPos n : 0<t n := crossoverBulkCompactHeatStep_pos (by exact_mod_cast hW₀ n)
    (by linarith only [hBulk n,hδ])
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (hPos n) _
  let μ' n := (μ n).withDensity (g n)
  have hg n : Measurable (g n) := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
  have hp n : Measurable (p n) := measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _
  have hProd n : (μ' n).prod (σ n)=(ρ n).withDensity (d n) := by
    have hwp : Measurable (fun z : Ω n×(Fin (l n)→X) ↦ w n z.1*p n z.2) :=
      ((hw n).comp measurable_fst).mul ((hp n).comp measurable_snd)
    rw [show σ n=((ν n).prod (κ n)).withDensity (fun z ↦ w n z.1*p n z.2) from
      prod_withDensity (hw n) (hp n)]
    exact prod_withDensity (hg n) hwp
  have hMass n : (μ' n) univ≠0 := by
    have hs : Function.support (g n)=univ := by
      ext x
      simp only [Function.mem_support,g,ENNReal.ofReal_ne_zero_iff,Real.exp_pos,mem_univ]
    change ((μ n).withDensity (g n)) univ≠0
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply ne_of_gt
    rw [lintegral_pos_iff_support (hg n),hs,measure_univ]
    exact zero_lt_one
  have hσ : ∀ᶠ n in atTop,σ n univ≠⊤ := by
    filter_upwards [hI] with n hn hTop
    let : IsProbabilityMeasure ((ν n).prod (κ n)) := Measure.prod.instIsProbabilityMeasure (ν n) (κ n)
    let : SFinite (σ n) := by
      rw [show σ n=((ν n).prod (κ n)).withDensity (fun z ↦ w n z.1*p n z.2) from
        prod_withDensity (hw n) (hp n)]
      exact Measure.withDensity.instSFinite
    have he : ((ρ n).withDensity (d n)) univ=(μ' n) univ*σ n univ := by
      rw [← hProd n,← univ_prod_univ,Measure.prod_prod]
    exact hn.1 (by rw [he,hTop,ENNReal.mul_top (hMass n)])
  have hφ n : Measurable (φ n) := Complex.continuous_exp.measurable.comp
    (measurable_crossoverBulkScalarAngularPhase_comp (k:=k) (l:=l n) (hAnchor n) (hZ n))
  let ψ' (n : ℕ) (z : Ω n×(Fin (l n)→X)) := ψ n z*φ n z.1
  have hψ' n : Measurable (ψ' n) := (hψ n).mul ((hφ n).comp measurable_fst)
  have hBound' n z : ‖ψ' n z‖≤P := by
    change ‖ψ n z*φ n z.1‖≤P
    rw [norm_mul,show ‖φ n z.1‖=1 from norm_exp_crossoverBulkScalarAngularPhase _ _,mul_one]
    exact hBound n z
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  have hRat : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    apply hRatio.congr
    intro n
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hI' : ∀ᶠ n in atTop,Integrable (fun z ↦ (B n).indicator (f n) z-Complex.exp c)
      ((μ' n).prod (σ n)) := hI.mono fun n hn ↦ by rw [hProd n]; exact hn.2
  have hMean' : Tendsto (fun n ↦ ∫ z,‖(B n).indicator (f n) z-Complex.exp c‖
      ∂(μ' n).prod (σ n)) atTop (𝓝 0) := hMean.congr fun n ↦ by rw [hProd n]
  have h := tendsto_integral_crossoverBulkScalarFactor_radial_weighted_tests (k:=k)
    hδ hδ₁ a a₀ ha hA (.of_forall hBulk) l W hl hW hRat σ hσ
    (fun n ↦ (B n).indicator (f n)) (Complex.exp c) ψ' hψ' hBound' cTest hTest hI' hMean'
  exact h.congr fun n ↦ by
    change (∫ z,ψ' n z.2*(B n).indicator (f n) z ∂(μ' n).prod (σ n))=_
    rw [hProd n]

end NHBandPoisson
