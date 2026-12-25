module

public import NHBandPoisson.CrossoverBulkPhysicalFrameTightness
public import NHBandPoisson.CrossoverBulkPhysicalRetainedSteps

/-! The deterministic border comparison transfers to retained samples
once the positive physical frames are tight. -/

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

set_option maxHeartbeats 6200000 in
theorem tendsto_measure_crossoverBulkPhysicalBorderDeterminant_sub_sampled_on_retained
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (z : ℕ→F→ℂ) (hz : ∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D B : M) (hDt : D.trace=0) (hBt : B.trace=0)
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
    ∀ ε>0,Tendsto (fun n ↦ ρ n {v | v∈A n ∧
      ε<‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n v) (y n v) v.1 (W n) D B-
        crossoverCenterPhysicalSampledDeterminant (x n v) (anchor n v.2.1) (γ n v)
          (W n*(1-‖a n‖^2)) D B‖}) atTop (𝓝 0) := by
  intro ρ E A γ x y ε hε
  let c := Real.exp 1+2
  have hc : 1≤c := by unfold c; linarith only [Real.exp_nonneg 1]
  let s n := c*b n
  have hs₀ n : 0≤s n := mul_nonneg (zero_le_one.trans hc) (hb₀ n)
  have hs : Tendsto s atTop (𝓝 0) := by simpa only [mul_zero] using hb.const_mul c
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη ↦ ?_
  obtain ⟨d,hd,hdη⟩ : ∃ d : ℝ,0<d ∧ ENNReal.ofReal d≤η := by
    by_cases hTop : η=⊤
    · exact ⟨1,zero_lt_one,hTop ▸ le_top⟩
    · refine ⟨η.toReal,ENNReal.toReal_pos hη.ne' hTop,?_⟩
      rw [ENNReal.ofReal_toReal hTop]
  let e := d/(C+1)
  have he : 0<e := by unfold e; positivity
  obtain ⟨K,hK,hKtail⟩ := hTight e he
  have hClose := eventually_crossoverBulkPhysicalBorderDeterminant_close_to_sampled
    l hl hSize a hδ ha z hz W hW hWidth hTime D B hDt hBt hK.le s hs hs₀ hε
  filter_upwards [hMass,hKtail,hClose,hb.eventually_le_const zero_lt_one] with n hn hnK hnClose hnB
  let H := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm ⁻¹' crossoverPhysicalFrameHeightExit K
  have hIn : {v : E n | v∈A n ∧
      ε<‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n v) (y n v) v.1 (W n) D B-
        crossoverCenterPhysicalSampledDeterminant (x n v) (anchor n v.2.1) (γ n v)
          (W n*(1-‖a n‖^2)) D B‖} ⊆ univ×ˢ(univ×ˢH) := by
    rintro v ⟨hv,hFar⟩
    refine ⟨mem_univ _,mem_univ _,?_⟩
    by_contra hGood
    have hFrames i : ‖ginibreFramePhysicalPrefix (x n v) i‖≤K ∧
        ‖(ginibreFramePhysicalPrefix (x n v) i)⁻¹‖≤K :=
      max_le_iff.mp (le_of_not_gt fun h ↦ hGood ⟨i,h⟩)
    obtain ⟨hClosed,hStep⟩ := crossoverBulkRetainedNormalizedChart_physical_steps (anchor n) (Z n) hnB hv
    have hbs : b n≤s n := by
      unfold s
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (hb₀ n)]
    have hPhysical (i : J[l n]) :
        ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n v) i)≤s n ∧
          ‖v.1 i-1‖≤s n ∧ ‖(γ n v i).val-1‖≤s n :=
      ⟨(hStep i).1.trans hbs,(hStep i).2.1.trans hbs,(hStep i).2.2⟩
    exact (not_lt_of_ge hFar.le) (hnClose (anchor n v.2.1) (x n v) (γ n v) v.1 hClosed hFrames hPhysical)
  have hBound : ρ n (univ×ˢ(univ×ˢH))≤ENNReal.ofReal d := by
    change ((μ n).prod ((ν n).prod (κ n))) (univ×ˢ(univ×ˢH))≤_
    rw [Measure.prod_prod,Measure.prod_prod,← mul_assoc]
    refine (mul_le_mul' hn hnK).trans ?_
    rw [← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    calc
      C*e ≤ (C+1)*e := mul_le_mul_of_nonneg_right (by linarith only []) he.le
      _ = d := by unfold e; field_simp [(show 0<C+1 by positivity).ne']
  exact ((measure_mono hIn).trans hBound).trans hdη

end NHBandPoisson
