module

public import NHBandPoisson.CrossoverBulkRetainedClipMeasure
public import NHBandPoisson.CrossoverSchurWeightedSmallEvents
public import NHBandPoisson.CrossoverBulkPhysicalFrameTightness

/-! Transfer Schur tail moments to Haar and the hard product reference
in the bulk mark coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem lintegral_prod_anchor_le
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [SFinite ν]
    {f : A×B→ℝ≥0∞} (hf : Measurable f) {K : ℝ≥0∞}
    (hK : ∀ a, (∫⁻ b,f (a,b) ∂ν)≤K) :
    (∫⁻ p,f p ∂μ.prod ν)≤K := by
  rw [lintegral_prod _ hf.aemeasurable]
  exact (lintegral_mono hK).trans_eq (by simp)

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "R" => J→M
local notation "Y" => J→U
local notation "V" => J×(F×F)→ℝ
local notation "C" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "E" => R×(Y×C)

set_option maxHeartbeats 2600000 in
theorem crossoverBulkHardSchurMoment_of_reference
    (N : Measure E) [SFinite N] (P : Measure (X×(R×Y))) [SFinite P] (m : ℝ≥0∞)
    (hMap : m • P.map (fun p ↦ (p.2.1,(p.2.2,ginibreFrameQuadraticReadoutEquiv (k+1) l p.1)))=N)
    (a : ℂ) (z : F→ℂ) (W r : ℝ) (Z : Y→V) (hZ : Measurable Z) (j : ℕ) {K : ℝ≥0∞} :
    let H := complexUnitaryHaar F
    let γ (y : Y) := crossoverCompactDecodedChartIncrements (Z y)
    let read := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm
    (∀ u : U, (∫⁻ p,(ginibreCanonicalSchurEnergyTail a z W r p.1 p.2.1
      (ginibreClosedHeightReadout u (γ p.2.2)))^j ∂P)≤K) →
    (∫⁻ p,(ginibreCanonicalSchurEnergyTail a z W r (read p.2.2.2) p.2.1
      (ginibreClosedHeightReadout p.1 (γ p.2.2.1)))^j ∂H.prod N)≤m*K := by
  intro H γ read hTail
  let f (p : U×E) := (ginibreCanonicalSchurEnergyTail a z W r (read p.2.2.2) p.2.1
    (ginibreClosedHeightReadout p.1 (γ p.2.2.1)))^j
  let x (p : U×E) := read p.2.2.2
  let rad (p : U×E) := p.2.1
  let y (p : U×E) := ginibreClosedHeightReadout p.1 (γ p.2.2.1)
  have hx : Measurable x := read.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hr : Measurable rad := measurable_fst.comp measurable_snd
  have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
  have hy : Measurable y := (measurable_ginibreClosedHeightReadout l).comp (measurable_fst.prodMk
    (hγ.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hf : Measurable f := by
    let g (p : X×R×(J→U)) := ginibreCanonicalSchurEnergyTail a z W r p.1 p.2.1 p.2.2
    let ins (p : U×E) : X×R×(J→U) := (x p,rad p,y p)
    have hg : Measurable g := measurable_ginibreCanonicalSchurEnergyTail a z W r
    exact (hg.comp (show Measurable ins from hx.prodMk (hr.prodMk hy))).pow_const j
  exact lintegral_prod_anchor_le H N hf (fun u ↦ by
    let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
    let φ (p : X×(R×Y)) : E := (p.2.1,(p.2.2,e p.1))
    have hφ : Measurable φ := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk (e.measurable.comp measurable_fst))
    let g (s : E) := f (u,s)
    have hg : Measurable g := hf.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ s,g s ∂N)≤_
    rw [← hMap,lintegral_smul_measure,smul_eq_mul,lintegral_map hg hφ]
    apply mul_le_mul' le_rfl
    have hEq (p : X×(R×Y)) :
        g (φ p)=(ginibreCanonicalSchurEnergyTail a z W r p.1 p.2.1
          (ginibreClosedHeightReadout u (γ p.2.2)))^j := by
      dsimp only [g,f,φ,read]
      rw [show (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm (e p.1)=p.1 from e.symm_apply_apply p.1]
    simpa only [hEq] using hTail u)

theorem lintegral_prod_of_angular_moment_bound
    (α : Measure U) (β : Measure R) (γ : Measure Y) (κ : Measure C)
    [IsProbabilityMeasure α] [SFinite β] [SFinite γ] [SFinite κ]
    {f : U×Y→ℝ≥0∞} (hf : Measurable f) {K : ℝ≥0∞}
    (hK : ∀ u, (∫⁻ y,f (u,y) ∂γ)≤K) :
    (∫⁻ p : U×E,f (p.1,p.2.2.1) ∂α.prod (β.prod (γ.prod κ)))≤β univ*(κ univ*K) := by
  let g (p : U×E) := f (p.1,p.2.2.1)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  refine lintegral_prod_anchor_le α _ hg (fun u ↦ ?_)
  let f₀ (p : Y×C) := f (u,p.1)
  have hf₀ : Measurable f₀ := hf.comp (measurable_const.prodMk measurable_fst)
  let f₁ (p : E) := f₀ p.2
  have hf₁ : Measurable f₁ := hf₀.comp measurable_snd
  change (∫⁻ p,f₁ p ∂β.prod (γ.prod κ))≤_
  rw [lintegral_prod _ hf₁.aemeasurable]
  simp only [f₁,lintegral_const]
  rw [lintegral_prod _ hf₀.aemeasurable]
  simp only [f₀,lintegral_const]
  rw [lintegral_mul_const'' (κ univ) (show AEMeasurable (fun y ↦ f (u,y)) γ from
    (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
  rw [mul_comm _ (β univ),mul_comm _ (κ univ)]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hK u))

theorem crossoverBulkHardReference_heightExit_measure
    (α : Measure U) (β : Measure R) (γ : Measure Y) (κ : Measure C)
    [IsProbabilityMeasure α] [SFinite β] [SFinite γ] [SFinite κ] (B : ℝ) :
    let D := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm ⁻¹' crossoverPhysicalFrameHeightExit B
    (α.prod (β.prod (γ.prod κ))) ((fun p : U×E ↦ p.2.2.2) ⁻¹' D)=β univ*(γ univ*κ D) := by
  intro D
  have hD : MeasurableSet D := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm.measurable
    (measurableSet_crossoverPhysicalFrameHeightExit B)
  have hEq : (fun p : U×E ↦ p.2.2.2) ⁻¹' D=univ ×ˢ (univ ×ˢ (univ ×ˢ D)) := by
    ext p
    simp
  rw [hEq,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]

theorem lintegral_pow_two_le_of_fourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω→ℝ≥0∞}
    (hf : Measurable f) {K Kmass : ℝ≥0∞} (hK : (∫⁻ p,(f p)^4 ∂μ)≤K) (hM : μ univ≤Kmass) :
    (∫⁻ p,(f p)^2 ∂μ)≤K^(1/2:ℝ)*Kmass^(1/2:ℝ) := by
  have h := lintegral_mul_le_of_square_bounds μ (hf.pow_const 2) (measurable_const (a := (1:ℝ≥0∞)))
    (f:=fun p ↦ (f p)^2) (g:=fun _ ↦ 1) (K:=K) (H:=Kmass) (by simpa only [← pow_mul] using hK) (by simpa using hM)
  simpa only [mul_one] using h

end NHBandPoisson
