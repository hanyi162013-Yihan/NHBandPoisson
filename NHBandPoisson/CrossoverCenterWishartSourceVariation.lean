module

public import NHBandPoisson.CrossoverCenterJointSourceProbability
public import NHBandPoisson.CrossoverCenterPhysicalSourceVariation
public import NHBandPoisson.CrossoverCenterTruePhysicalDeterminantProbability

/-! Under the independent Wishart determinant tilt, moving microscopic
sources change the actual centered border by a term vanishing in
probability. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l] × (F[k] × F[k]) → ℝ)
local notation "R[" k "," l "]" => J[l] → M[k]

set_option maxHeartbeats 5750000 in
theorem tendsto_measure_crossoverCenterWishartPhysicalBorder_moving_source
    {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n)) [∀ n,SFinite (ν n)]
    {C : ℝ≥0∞} (hC : C≠⊤) (hMass : ∀ᶠ n in atTop,ν n univ≤C)
    (k : ℕ) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (a : U[k]) (Z : ∀ n,Ω n→V[k,l n]) (hZ : ∀ n,Measurable (Z n))
    (S : ℕ → ℝ) (hS₀ : ∀ n,0≤S n) (hS : Tendsto S atTop (𝓝 0))
    (D A : ℕ → M[k]) (D₀ A₀ : M[k]) (hD : Tendsto D atTop (𝓝 D₀)) (hA : Tendsto A atTop (𝓝 A₀)) :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let νR n := crossoverCenterWishartRadialTilt k (l n) (W n)
    let μ n := (ν n).prod (Q n)
    let σ n := ((ν n).prod (νR n)).prod (Q n)
    let γ n (ω : Ω n) := crossoverCompactDecodedChartIncrements (Z n ω)
    let Y n (ω : Ω n) := ginibreClosedHeightReadout a (γ n ω)
    Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
      (fun z : Ω n × X[k,l n] ↦ Z n z.1)
      (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0) →
    ∀ e>0,Tendsto (fun n ↦ σ n {z |
      e<‖crossoverCenterPhysicalBorderDeterminant z.2 (Y n z.1.1) z.1.2 (W n) (D n) (A n) -
         crossoverCenterPhysicalBorderDeterminant z.2 (Y n z.1.1) z.1.2 (W n) D₀ A₀‖}) atTop (𝓝 0) := by
  intro Q νR μ σ γ Y hChart e he
  let Ξ n := (Ω n × R[k,l n]) × X[k,l n]
  let ρ n := (ν n).prod (νR n)
  let : ∀ n, IsProbabilityMeasure (νR n) := fun n ↦ isProbabilityMeasure_crossoverCenterWishartRadialTilt k (l n) (W n)
  let : ∀ n, IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let : ∀ n, SFinite (ρ n) := fun n ↦ inferInstanceAs (SFinite ((ν n).prod (νR n)))
  let π n (z : Ξ n) : Ω n × X[k,l n] := (z.1.1,z.2)
  have hπ (n : ℕ) : MeasurePreserving (π n) (σ n) (μ n) :=
    measurePreserving_crossoverForgetIndependent (ν n) (νR n) (Q n)
  let H n := crossoverCenterPhysicalChartComplement
    (fun z : Ω n × X[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n)
  have hH (n : ℕ) : MeasurableSet (H n) :=
    measurableSet_crossoverCenterPhysicalChartComplement ((hZ n).comp measurable_fst)
      (measurable_ginibreFrameQuadraticReadout.comp measurable_snd) _
  have hChart' : Tendsto (fun n ↦ σ n ((π n) ⁻¹' H n)) atTop (𝓝 0) :=
    hChart.congr fun n ↦ ((hπ n).measure_preimage (hH n).nullMeasurableSet).symm
  have hMass' : ∀ᶠ n in atTop,ρ n univ≤ C := by
    filter_upwards [hMass] with n hn
    change ((ν n).prod (νR n)) univ≤C
    rwa [← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=νR n),mul_one]
  obtain ⟨_,T,hT₀,hT,hRad⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWidth hTime
  let B n := (ginibreScalarWishartTube (k:=k) (l:=l n) (T n))ᶜ
  have hRad' : Tendsto (fun n ↦ σ n {z : Ξ n | ∃ i,T n < ‖z.1.2 i-1‖}) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hRad
    simp only [Function.comp_def,mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hMass] with n hn
    have hEq : {z : Ξ n | ∃ i,T n < ‖z.1.2 i-1‖} = (univ×ˢ B n)×ˢ univ := by
      ext z
      change (∃ i,T n < ‖z.1.2 i-1‖) ↔ ((True ∧ ¬ ∀ i, ‖z.1.2 i-1‖ ≤ T n) ∧ True)
      simp only [true_and,and_true,not_forall,not_le]
    rw [hEq,show σ n=((ν n).prod (νR n)).prod (Q n) from rfl,Measure.prod_prod,Measure.prod_prod]
    exact (mul_le_mul' (mul_le_mul' hn le_rfl)
      (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)).trans_eq (mul_one _)
  obtain ⟨s,hs,hs₀,hTube⟩ := exists_eventually_crossoverCenterTruePhysicalTube
    ρ hC hMass' k l W hL hW hWidth hτ hTime (fun n z ↦ Z n z.1) (fun _ z ↦ z.1.2)
    S T hS hT hS₀ hT₀ hChart' hRad'
  apply ENNReal.tendsto_nhds_zero.2
  intro η hη
  obtain ⟨d,_,hd,hη'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  obtain ⟨K,hK,hSmall⟩ := hTube d (ENNReal.ofReal_pos.mp hd)
  have hDet := eventually_crossoverCenterPhysicalBorderDeterminant_moving_source
    l hSize (fun n ↦ (W n:ℝ)) (fun n ↦ by exact_mod_cast hW n) hTime D A D₀ A₀ hD hA hK s hs hs₀ he
  filter_upwards [hSmall,hDet] with n hn hd
  refine ((measure_mono ?_).trans hn).trans hη'.le
  intro z hz
  change e < ‖crossoverCenterPhysicalBorderDeterminant z.2 (Y n z.1.1) z.1.2 (W n) (D n) (A n) -
    crossoverCenterPhysicalBorderDeterminant z.2 (Y n z.1.1) z.1.2 (W n) D₀ A₀‖ at hz
  intro h
  refine (not_lt_of_ge (hd z.2 (Y n z.1.1) z.1.2 h.2.1 ?_).le) hz
  intro i
  obtain ⟨hx,hR,hγ⟩ := h.2.2 i
  exact ⟨hx,hR,(norm_ginibreClosedHeightReadout_rotate_sub a (γ n z.1.1) h.1 i).trans_le hγ⟩

end NHBandPoisson
