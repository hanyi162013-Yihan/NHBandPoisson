module

public import NHBandPoisson.CrossoverBulkPhysicalRadialRatio
public import NHBandPoisson.CrossoverBulkPhysicalRetainedSteps

/-! The microscopic radial correction is uniformly close to one on
the same retained chart used in the bulk scalar integral. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ

set_option maxHeartbeats 5800000 in
theorem eventually_crossoverBulkRetainedRadialCorrection_near_one_movingOffsets
    {Ω : ℕ→Type*}
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : ℕ→F→ℂ) (hd : ∀ n,(Matrix.diagonal (d n)).trace=0)
    {Q : ℝ} (hQ : 0≤Q) (hNorm : ∀ n,‖Matrix.diagonal (d n)‖≤Q)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (anchor : ∀ n,Ω n→U) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) {e : ℝ} (he : 0<e) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let A n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let G (n : ℕ) (z : E n) (f : F→ℂ) :=
      let x := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm z.2.2
      let y := ginibreClosedHeightReadout (anchor n z.2.1) (crossoverCompactDecodedChartIncrements (Z n z.2.1))
      ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x)
        (fun i ↦ z.1 i-ginibreRingRadialShift f y i) y (a n)
    ∀ᶠ n in atTop,∀ z∈A n,IsUnit (G n z (fun _ ↦ a n)).det ∧
      IsUnit (G n z (fun j ↦ a n+(σ n:ℂ)*d n j)).det ∧
      ‖(G n z (fun j ↦ a n+(σ n:ℂ)*d n j)).det/(G n z (fun _ ↦ a n)).det-1‖<e := by
  intro σ A E G
  let c := Real.exp 1+2
  let s n := c*b n
  have hc : 1≤c := by unfold c; linarith only [Real.exp_nonneg 1]
  have hs₀ n : 0≤s n := mul_nonneg (zero_le_one.trans hc) (hb₀ n)
  have hs : Tendsto s atTop (𝓝 0) := by simpa only [mul_zero] using hb.const_mul c
  let K := Real.sqrt (max 1 (τ+1))
  have hK : 0≤K := Real.sqrt_nonneg _
  have hσ n : 0≤σ n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hScale : ∀ᶠ n in atTop,σ n≤K/(l n+1:ℝ) := by
    filter_upwards [hRatio.eventually_le_const (lt_add_one τ)] with n hn
    have hL : 0<(l n+1:ℝ) := by positivity
    apply (le_div_iff₀ hL).mpr
    rw [mul_comm,show (l n+1:ℝ)*σ n=Real.sqrt ((l n+1:ℝ)/W n) from crossover_microscopic_scale hL (hW n)]
    exact Real.sqrt_le_sqrt (hn.trans (le_max_right _ _))
  have hNear := eventually_crossoverBulkPhysicalRadialShift_ratio_near_one_movingOffsets
    l hl hSize a hδ ha d hd hQ hNorm σ hσ hK hScale s hs hs₀ (lt_min he (by norm_num : (0:ℝ)<1))
  filter_upwards [hb.eventually_le_const zero_lt_one,hNear] with n hn hClose z hz
  let x := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm z.2.2
  let γ := crossoverCompactDecodedChartIncrements (Z n z.2.1)
  let y := ginibreClosedHeightReadout (anchor n z.2.1) γ
  obtain ⟨hClosed,hSmall⟩ := crossoverBulkRetainedNormalizedChart_physical_steps (anchor n) (Z n) hn hz
  have hbs : b n≤s n := by
    unfold s
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (hb₀ n)]
  have hLocal (i : J[l n]) :
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤s n ∧
        ‖z.1 i-1‖≤s n ∧ ‖(y (finRotate (l n+1) i)).val-(y i).val‖≤s n := by
    refine ⟨(hSmall i).1.trans hbs,(hSmall i).2.1.trans hbs,?_⟩
    rw [norm_ginibreClosedHeightReadout_rotate_sub (anchor n z.2.1) γ hClosed]
    exact (hSmall i).2.2
  have hC : ‖(G n z (fun j ↦ a n+(σ n:ℂ)*d n j)).det/(G n z (fun _ ↦ a n)).det-1‖<min e 1 :=
    hClose x y z.1 hLocal
  have hG : (G n z (fun _ ↦ a n)).det≠0 := by
    intro h
    rw [h,div_zero,zero_sub,norm_neg,norm_one] at hC
    exact (not_lt_of_ge (min_le_right _ _)) hC
  have hG' : (G n z (fun j ↦ a n+(σ n:ℂ)*d n j)).det≠0 := by
    intro h
    rw [h,zero_div,zero_sub,norm_neg,norm_one] at hC
    exact (not_lt_of_ge (min_le_right _ _)) hC
  exact ⟨isUnit_iff_ne_zero.mpr hG,isUnit_iff_ne_zero.mpr hG',hC.trans_le (min_le_left _ _)⟩

set_option maxHeartbeats 5800000 in
theorem eventually_crossoverBulkRetainedRadialCorrection_near_one
    {Ω : ℕ→Type*}
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (anchor : ∀ n,Ω n→U) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) {e : ℝ} (he : 0<e) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let A n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let G (n : ℕ) (z : E n) (f : F→ℂ) :=
      let x := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm z.2.2
      let y := ginibreClosedHeightReadout (anchor n z.2.1) (crossoverCompactDecodedChartIncrements (Z n z.2.1))
      ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x)
        (fun i ↦ z.1 i-ginibreRingRadialShift f y i) y (a n)
    ∀ᶠ n in atTop,∀ z∈A n,IsUnit (G n z (fun _ ↦ a n)).det ∧
      IsUnit (G n z (fun j ↦ a n+(σ n:ℂ)*d j)).det ∧
      ‖(G n z (fun j ↦ a n+(σ n:ℂ)*d j)).det/(G n z (fun _ ↦ a n)).det-1‖<e :=
  eventually_crossoverBulkRetainedRadialCorrection_near_one_movingOffsets l hl hSize a hδ ha (fun _ ↦ d) (fun _ ↦ hd)
    (norm_nonneg _) (fun _ ↦ le_rfl) W hW hRatio anchor Z b hb₀ hb he

end NHBandPoisson
