module

public import NHBandPoisson.CrossoverCenterTruePhysicalDeterminantProbability
public import NHBandPoisson.CrossoverCenterPhysicalBorderMeasurable
public import NHBandPoisson.CrossoverCenterWishartTiltedTube

/-! An independent radial probability with a shrinking tube can be
integrated into the actual centered border without changing a bounded
marked limit of the sampled determinant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Rad[" k "," l "]" => J[l]→M[k]

set_option maxHeartbeats 8400000 in
theorem tendsto_integral_crossoverCenterPhysicalDeterminant_independentRadial
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n)) [∀ n,SFinite (ν n)]
    {B : ℝ≥0∞} (hB : B≠⊤) (hMass : ∀ᶠ n in atTop,ν n univ≤B)
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (u₀ : G[k]) (D A : M[k]) (Z : ∀ n,Ω n→V[k,l n]) (hZ : ∀ n,Measurable (Z n))
    (ρ : ∀ n,Measure (Rad[k,l n])) [∀ n,IsProbabilityMeasure (ρ n)]
    (S T : ℕ→ℝ) (hS : Tendsto S atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 0))
    (hS₀ : ∀ n,0≤S n) (hT₀ : ∀ n,0≤T n)
    (hRad : Tendsto (fun n ↦ ρ n (ginibreScalarWishartTube (k:=k) (l:=l n) (T n))ᶜ) atTop (𝓝 0))
    (w : ∀ n,Ω n×U[k,l n]→ℂ) (hw : ∀ n,Measurable (w n))
    {C : ℝ} (hC : 0≤C) (hWb : ∀ᶠ n in atTop,∀ z,‖w n z‖≤C)
    (f : ℂ→ᵇℂ) (hf : UniformContinuous f) {c : ℂ} :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let μ n := (ν n).prod (Q n)
    let μ' n := ((ν n).prod (ρ n)).prod (Q n)
    let γ n (ω : Ω n) := crossoverCompactDecodedChartIncrements (Z n ω)
    let F₂ n (z : Ω n×U[k,l n]) := crossoverCenterPhysicalSampledDeterminant z.2 u₀ (γ n z.1) (W n) D A
    let F₁ n (z : (Ω n×Rad[k,l n])×U[k,l n]) := crossoverCenterPhysicalBorderDeterminant z.2
      (ginibreClosedHeightReadout u₀ (γ n z.1.1)) z.1.2 (W n) D A
    let p n (z : (Ω n×Rad[k,l n])×U[k,l n]) : Ω n×U[k,l n] := (z.1.1,z.2)
    Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
      (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0) →
    (∀ n,Measurable (F₂ n)) →
    Tendsto (fun n ↦ ∫ z,w n z*f (F₂ n z) ∂μ n) atTop (𝓝 c) →
    Tendsto (fun n ↦ ∫ z,w n (p n z)*f (F₁ n z) ∂μ' n) atTop (𝓝 c) := by
  intro Q μ μ' γ F₂ F₁ p hChart hF₂ hMain
  let : ∀ n,IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hQ₁ (n : ℕ) : Q n univ≤1 := ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _
  let : ∀ n,SFinite ((ν n).prod (ρ n)) := fun _ ↦ inferInstance
  have hp (n : ℕ) : MeasurePreserving (p n) (μ' n) (μ n) := by
    have hm : Measurable (p n) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    refine ⟨hm,?_⟩
    change (((ν n).prod (ρ n)).prod (Q n)).map (Prod.map Prod.fst id)=(ν n).prod (Q n)
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,Measure.map_fst_prod,
      measure_univ (μ:=ρ n),one_smul,Measure.map_id]
  have hν' : ∀ᶠ n in atTop,((ν n).prod (ρ n)) univ≤B := by
    filter_upwards [hMass] with n hn
    rwa [← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=ρ n),mul_one]
  have hMass' : ∀ᶠ n in atTop,μ' n univ≤B := by
    filter_upwards [hν'] with n hn
    change (((ν n).prod (ρ n)).prod (Q n)) univ≤B
    rw [← univ_prod_univ,Measure.prod_prod]
    exact (mul_le_mul' hn (hQ₁ n)).trans_eq (mul_one _)
  let E n := crossoverCenterPhysicalChartComplement
    (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n)
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_crossoverCenterPhysicalChartComplement ((hZ n).comp measurable_fst)
      (measurable_ginibreFrameQuadraticReadout.comp measurable_snd) _
  have hChart' : Tendsto (fun n ↦ μ' n ((p n) ⁻¹' (E n))) atTop (𝓝 0) :=
    hChart.congr fun n ↦ ((hp n).measure_preimage (hE n).nullMeasurableSet).symm
  have hRad' : Tendsto (fun n ↦ μ' n {z | ∃ i,T n<‖z.1.2 i-1‖}) atTop (𝓝 0) := by
    let A₀ n := (ginibreScalarWishartTube (k:=k) (l:=l n) (T n))ᶜ
    have hMul := (ENNReal.continuous_const_mul hB).continuousAt.tendsto.comp hRad
    have hLim : Tendsto (fun n ↦ B*ρ n (A₀ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using hMul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hMass] with n hn
    have hSet : {z : (Ω n×Rad[k,l n])×U[k,l n] | ∃ i,T n<‖z.1.2 i-1‖}=
        (univ×ˢ(A₀ n))×ˢuniv := by
      ext z
      simp only [A₀,ginibreScalarWishartTube,mem_compl_iff,mem_ofPred_eq,mem_prod,
        mem_univ,true_and,and_true,not_forall,not_le]
    rw [hSet,show μ' n= _ from rfl,Measure.prod_prod,Measure.prod_prod]
    exact (mul_le_mul' (mul_le_mul' hn le_rfl) (hQ₁ n)).trans_eq (mul_one _)
  have hClose : ∀ ε>0,Tendsto (fun n ↦ μ' n {z | ε<‖F₁ n z-F₂ n (p n z)‖}) atTop (𝓝 0) := by
    exact tendsto_measure_crossoverCenterTruePhysicalDeterminant_sub_sampled
      (fun n ↦ (ν n).prod (ρ n)) hB hν' k l W hl hSize hW hWidth hτ hTime u₀ D A
      (fun n z ↦ Z n z.1) (fun _ z ↦ z.1.2) S T hS hT hS₀ hT₀ hChart' hRad'
  have hF₁ (n : ℕ) : Measurable (F₁ n) := by
    let X := (Ω n×Rad[k,l n])×U[k,l n]
    let q (z : X) : G[k]×(J[l n]→G[k]) := (u₀,γ n z.1.1)
    let y (z : X) := ginibreClosedHeightReadout (q z).1 (q z).2
    have hγ : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
    have hq : Measurable q := measurable_const.prodMk (hγ.comp (measurable_fst.comp measurable_fst))
    have hy : Measurable y := (measurable_ginibreClosedHeightReadout (l n)).comp hq
    exact measurable_crossoverCenterPhysicalBorderDeterminant measurable_snd hy
      (measurable_snd.comp measurable_fst) (W n) D A
  have hIntegral : Tendsto (fun n ↦ ∫ z,w n (p n z)*f (F₂ n (p n z)) ∂μ' n) atTop (𝓝 c) := by
    refine hMain.congr fun n ↦ ?_
    rw [← (hp n).map_eq]
    exact integral_map (hp n).measurable.aemeasurable
      (((hw n).mul (f.continuous.measurable.comp (hF₂ n))).aestronglyMeasurable)
  have hDiff := tendsto_integral_crossoverUniformlyContinuousMarkedTest_sub_zero μ' hB hMass'
    F₁ (fun n ↦ F₂ n ∘ p n) (fun n ↦ w n ∘ p n) hF₁
    (fun n ↦ (hF₂ n).comp (hp n).measurable) (fun n ↦ (hw n).comp (hp n).measurable)
    hClose hC (hWb.mono fun n hn z ↦ hn (p n z)) f hf
  have h := hDiff.add hIntegral
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h

end NHBandPoisson
