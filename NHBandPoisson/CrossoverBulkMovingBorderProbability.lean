module

public import NHBandPoisson.CrossoverBulkRetainedBorderBound
public import NHBandPoisson.CrossoverBulkPhysicalBorderProbability
public import NHBandPoisson.CrossoverBulkScalarAnchorCovariance
public import NHBandPoisson.CrossoverMovingMarkProduct

/-! The finite bulk border is stable in measure under a moving
microscopic source on the retained chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 4500000 in
theorem tendsto_measure_crossoverBulkPhysicalBorderDeterminant_movingSources
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (l : ℕ→ℕ) (hSize : ∀ᶠ n in atTop,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (z : ℕ→F→ℂ) (hz : ∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ} (hτ : 0<τ)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D T : ℕ→M) (D₀ T₀ : M) (hD : Tendsto D atTop (𝓝 D₀)) (hT : Tendsto T atTop (𝓝 T₀))
    (anchor : ∀ n,Ω n→G) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (μ : ∀ n,Measure (J[l n]→M)) (ν : ∀ n,Measure (Ω n))
    (κ : ∀ n,Measure (Fin (l n)→X)) [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    {C : ℝ} (hC : 0≤C)
    (hMass : ∀ᶠ n in atTop,(μ n) univ*(ν n) univ≤ENNReal.ofReal C)
    (hTight : ∀ e>0,∃ K>0,∀ᶠ n in atTop,κ n
      (((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm) ⁻¹' crossoverPhysicalFrameHeightExit K)≤ENNReal.ofReal e) :
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let A n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
    let γ (n : ℕ) (v : E n) := crossoverCompactDecodedChartIncrements (Z n v.2.1)
    let x (n : ℕ) (v : E n) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm v.2.2
    let y (n : ℕ) (v : E n) := ginibreClosedHeightReadout (anchor n v.2.1) (γ n v)
    let P n (v : E n) (D T : M) :=
      crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n v) (y n v) v.1 (W n) D T
    ∀ ε>0,Tendsto (fun n ↦ ρ n {v | v∈A n ∧ ε<‖P n v (D n) (T n)-P n v D₀ T₀‖}) atTop (𝓝 0) := by
  intro ρ E A γ x y P ε hε
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη ↦ ?_
  obtain ⟨p,_,hp,hpη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  let e := p/(C+1)
  have he : 0<e := div_pos (ENNReal.ofReal_pos.mp hp) (by positivity)
  obtain ⟨K₀,hK₀,hTube⟩ := hTight e he
  let K := max 1 (K₀+‖D₀‖+‖T₀‖+1)
  have hK : 1≤K := le_max_left _ _
  have hK₁ : K₀≤K := (by linarith only [norm_nonneg D₀,norm_nonneg T₀] :
    K₀≤K₀+‖D₀‖+‖T₀‖+1).trans (le_max_right _ _)
  have hD₁ : ‖D₀‖+1≤K := (by linarith only [hK₀.le,norm_nonneg T₀] :
    ‖D₀‖+1≤K₀+‖D₀‖+‖T₀‖+1).trans (le_max_right _ _)
  have hT₁ : ‖T₀‖+1≤K := (by linarith only [hK₀.le,norm_nonneg D₀] :
    ‖T₀‖+1≤K₀+‖D₀‖+‖T₀‖+1).trans (le_max_right _ _)
  have hDn := (hD.norm.eventually_le_const (lt_add_one _)).mono fun _ hn ↦ hn.trans hD₁
  have hTn := (hT.norm.eventually_le_const (lt_add_one _)).mono fun _ hn ↦ hn.trans hT₁
  obtain ⟨B,d,hB,hd,hClose⟩ := exists_eventually_crossoverBulkRetainedBorderDeterminant_source_bounds
    hδ hτ hK l hSize a ha z hz W hW hTime Z b hb₀ hb
  let s n := max ‖D n-D₀‖ ‖T n-T₀‖
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s,sub_self,norm_zero,max_self] using (hD.sub_const D₀).norm.max (hT.sub_const T₀).norm
  have hBs : Tendsto (fun n ↦ B*s n) atTop (𝓝 0) := by simpa only [mul_zero] using hs.const_mul B
  filter_upwards [hMass,hTube,hClose,hDn,hTn,hs.eventually_le_const hd,hBs.eventually_le_const hε]
    with n hMass hTube hClose hDn hTn hds hes
  let H := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm ⁻¹' crossoverPhysicalFrameHeightExit K₀
  have hSub : {v : E n | v∈A n ∧ ε<‖P n v (D n) (T n)-P n v D₀ T₀‖}⊆univ×ˢ(univ×ˢH) := by
    rintro v ⟨hv,hFar⟩
    refine ⟨mem_univ _,mem_univ _,?_⟩
    by_contra hExit
    have hK' i : ‖ginibreFramePhysicalPrefix (x n v) i‖≤K₀ ∧
        ‖(ginibreFramePhysicalPrefix (x n v) i)⁻¹‖≤K₀ :=
      max_le_iff.mp (le_of_not_gt fun hi ↦ hExit ⟨i,hi⟩)
    have hf : ∀ i,‖ginibreFramePhysicalPrefix (x n v) i‖≤K ∧
        ‖(ginibreFramePhysicalPrefix (x n v) i)⁻¹‖≤K :=
      fun i ↦ ⟨(hK' i).1.trans hK₁,(hK' i).2.trans hK₁⟩
    have hCut : v∈crossoverBulkRetainedNormalizedChart (fun _ : Ω n ↦ anchor n v.2.1) (Z n) (b n) :=
      (crossoverBulkRetainedNormalizedChart_anchor_eq _ _ _ _) ▸ hv
    have hh := hClose (anchor n v.2.1) v hCut hf D₀ T₀
      ((le_add_of_nonneg_right zero_le_one).trans hD₁)
      ((le_add_of_nonneg_right zero_le_one).trans hT₁)
    exact (not_lt_of_ge ((hh.2 (D n) (T n) hDn hTn hds).trans hes)) hFar
  refine (measure_mono hSub).trans ?_
  change ((μ n).prod ((ν n).prod (κ n))) (univ×ˢ(univ×ˢH))≤η
  rw [Measure.prod_prod,Measure.prod_prod,← mul_assoc]
  refine ((mul_le_mul' hMass hTube).trans ?_).trans hpη.le
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    C*e ≤ (C+1)*e := mul_le_mul_of_nonneg_right (by linarith) he.le
    _ = p := by unfold e; field_simp [(show 0<C+1 by positivity).ne']


set_option maxHeartbeats 4500000 in
theorem tendsto_measure_crossoverBulkPhysicalBorderDeterminant_movingOffsets
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (z z₀ : ℕ→F→ℂ) (hz : ∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε)
    (hz₀ : ∀ ε>0,∀ᶠ n in atTop,∀ j,‖z₀ n j‖≤1 ∧ ‖z₀ n j-a n‖≤ε)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ} (hτ : 0<τ)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D T : ℕ→M) (D₀ T₀ : M) (hD : Tendsto D atTop (𝓝 D₀)) (hT : Tendsto T atTop (𝓝 T₀))
    (hDt : D₀.trace=0) (hTt : T₀.trace=0)
    (anchor : ∀ n,Ω n→G) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (μ : ∀ n,Measure (J[l n]→M)) (ν : ∀ n,Measure (Ω n))
    (κ : ∀ n,Measure (Fin (l n)→X)) [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    {C : ℝ} (hC : 0≤C)
    (hMass : ∀ᶠ n in atTop,(μ n) univ*(ν n) univ≤ENNReal.ofReal C)
    (hTight : ∀ e>0,∃ K>0,∀ᶠ n in atTop,κ n
      (((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm) ⁻¹' crossoverPhysicalFrameHeightExit K)≤ENNReal.ofReal e) :
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let A n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
    let γ (n : ℕ) (v : E n) := crossoverCompactDecodedChartIncrements (Z n v.2.1)
    let x (n : ℕ) (v : E n) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm v.2.2
    let y (n : ℕ) (v : E n) := ginibreClosedHeightReadout (anchor n v.2.1) (γ n v)
    let P n (v : E n) (D T : M) :=
      crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n v) (y n v) v.1 (W n) D T
    let P₀ n (v : E n) :=
      crossoverBulkPhysicalBorderDeterminant (a n) (z₀ n) (x n v) (y n v) v.1 (W n) D₀ T₀
    ∀ ε>0,Tendsto (fun n ↦ ρ n {v | v∈A n ∧ ε<‖P n v (D n) (T n)-P₀ n v‖}) atTop (𝓝 0) := by
  intro ρ E A γ x y P P₀
  let S n (v : E n) := crossoverCenterPhysicalSampledDeterminant (x n v) (anchor n v.2.1) (γ n v)
    (W n*(1-‖a n‖^2)) D₀ T₀
  have hM := tendsto_measure_crossoverBulkPhysicalBorderDeterminant_movingSources
    l (.of_forall hSize) a hδ ha z hz W hW hτ hTime D T D₀ T₀ hD hT anchor Z b hb₀ hb
    μ ν κ hC hMass hTight
  have hFix := tendsto_measure_crossoverBulkPhysicalBorderDeterminant_sub_sampled_on_retained
    l hl hSize a hδ ha z hz W hW hWidth hTime D₀ T₀ hDt hTt anchor Z b hb₀ hb μ ν κ hC hMass hTight
  have hFix₀ := tendsto_measure_crossoverBulkPhysicalBorderDeterminant_sub_sampled_on_retained
    l hl hSize a hδ ha z₀ hz₀ W hW hWidth hTime D₀ T₀ hDt hTt anchor Z b hb₀ hb μ ν κ hC hMass hTight
  have hSym (e : ℝ) (he : 0<e) :
      Tendsto (fun n ↦ ρ n {v | v∈A n ∧ e<‖S n v-P₀ n v‖}) atTop (𝓝 0) := by
    simpa only [norm_sub_rev (S _ _) (P₀ _ _)] using hFix₀ e he
  exact tendsto_measure_crossoverMovingMark_sub_trans ρ A (fun n v ↦ P n v (D n) (T n))
    (fun n v ↦ P n v D₀ T₀) P₀ hM
    (tendsto_measure_crossoverMovingMark_sub_trans ρ A (fun n v ↦ P n v D₀ T₀) S P₀ hFix hSym)

end NHBandPoisson
