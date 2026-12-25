module

public import NHBandPoisson.CrossoverBulkAngularActualTraceLikelihood
public import NHBandPoisson.CrossoverBulkCompactHeatSchedule
public import NHBandPoisson.CrossoverBulkCompactChartData
public import NHBandPoisson.CrossoverBulkDecodedAngularExponentialEnergy
public import NHBandPoisson.CrossoverBulkDecodedAngularFourthLimit
public import NHBandPoisson.CrossoverBulkNormalizedReference

/-! The moving bulk heat clock and nonlinear decoder give the normalized
determinant limit on the reference product with the actual compact
likelihood on the same angular chart. -/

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
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 9000000 in
theorem exists_crossoverBulkHeatNormalizedScalarFactor_with_chart
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := ((r n+1:ℕ):ℝ)
    let t n := crossoverBulkCompactHeatStep (W n) (‖a n‖^2)
    let S := (3:ℝ)/(2*(1-‖a₀‖^2))
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n)).PosDef)
      (anchor : ∀ n,(J[l n]→G)→G), (∀ n,Measurable (anchor n)) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    ∃ (ε : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (D : ℝ)
      (b : ℕ→ℝ) (c : ℂ) (H : ℝ),
      0<ε ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) ε ζ Z ∧ 0≤D ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0≤H ∧
      let U n (x : J[l n]→G) := crossoverCompactChartLogAmplitude (t n) (W n) (‖a n‖^2)
        (Z n x) (ζ ∘ x) x
      let K n : Set (J[l n]→G) := {x | ∀ i,ginibreAngularStepEnergy (x i)<ε}
      let w n := (K n).indicator (Real.exp ∘ U n)
      let B n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      let E n := (J[l n]→M)×((J[l n]→G)×(Fin (l n)→X))
      let radius (n : ℕ) (z : E n) := crossoverBulkPhysicalChartSize (k:=k)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (crossoverCenterPhysicalAngularLog (anchor n z.2.1) (Z n z.2.1))
      let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
      CrossoverTendstoInProbability ν U (crossoverCompactLogAmplitudeLimit (k+1) (τ*S) S (‖a₀‖^2)) ∧
      (∀ n,Measurable (w n)) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧ (∫ x,(w n x)^2 ∂ν n)≤D) ∧
      (∀ A : ℝ,0≤A → ∃ C>0,∀ᶠ n in atTop,
        (∫⁻ x,ENNReal.ofReal (Real.exp (A*∑ i,‖crossoverCenterPhysicalAngularLog
          (anchor n x) (Z n x) i‖^2)) ∂ν n)≤ENNReal.ofReal C) ∧
      (∀ n,MeasurableSet (B n)) ∧ Tendsto (fun n ↦ (ρ n).real (B n)ᶜ) atTop (𝓝 0) ∧
      (∀ e>0,Tendsto (fun n ↦ (ρ n).real {z | e<‖(B n).indicator (f n) z-Complex.exp c‖}) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop,∀ z∈B n,‖f n z‖≤Real.exp (H*∑ i,(radius n z i)^2)) := by
  intro l W t S ν μ hK anchor hAnchor κ ρ
  let q n := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  let T := τ*S
  have hW n : 0<W n := by unfold W; positivity
  have hWlim : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  have hq (n : ℕ) : q n<1 := by unfold q; linarith only [hBulk n,hδ]
  have hq₀ : q₀<1 := by unfold q₀; linarith only [hA,hδ]
  have hT : 0<T := mul_pos hτ (div_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hq₀)))
  obtain ⟨ht,hScale,ht₀,hWidth,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ L n+2) W q hW hWlim hq₀ (ha.norm.pow 2) hq
    (hRatio.congr fun n ↦ by
      change (L n+2:ℝ)/W n=(((L n+2:ℕ):ℝ))/W n
      rw [Nat.cast_add,Nat.cast_ofNat])
  have hTime₁ : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hTime
  have hTime₂ : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    apply hTime₁.congr
    intro n
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hRat : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    apply hRatio.congr
    intro n
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hl₀ (n : ℕ) : 1≤l n := Nat.le_add_right _ _
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let R (n : ℕ) (_ : J[l n]→G) (_ : J[l n]) : M := 0
  let P (n : ℕ) (_ : J[l n]→G) (_ : J[l n]) : Block := ginibreSpecialFlatBlocks (k+1)
  obtain ⟨ε,ζ,Z,c₀,D,hε,hζ,hZ,hD,hRef,hAmp,hw,hW₂,_⟩ :=
    exists_crossoverBulkPhysicalCompactTrace_actualLikelihood_with_reference (k:=k)
      hδ hδ₁ a a₀ ha hA hBulk hT L hL t W ht ht₀ hW hTime₁ hWidth hScale anchor hAnchor R R P P
  obtain ⟨e,b₀,C,D₀,_,hεe,hb₀,hb₁,hC,hD₀,hLog,hZero,hHerm,hNorm,hNormSmall,hMom,hTr,hMem,hClosed,hTrace,hCompact⟩ := hRef
  obtain ⟨D₂,hD₂,hMom₂⟩ := hMom 2 (by decide)
  obtain ⟨D₄,hD₄,hMom₄⟩ := hMom 4 (by decide)
  obtain ⟨hY₂,B,hB,hEner₂⟩ := exists_integrable_and_eventually_integral_crossoverBulkDecodedAngularEnergy_le
    hT hb₀ hb₁ hC.le (by norm_num : (0:ℝ)≤1) l hl t ht ht₀ hTime₂ ζ
    hNorm hD₂.le (by simpa only [Nat.cast_ofNat] using hMom₂) Z hZ anchor hMem
  obtain ⟨hY₄,hEner₄⟩ := eventually_integrable_and_tendsto_integral_crossoverBulkDecodedAngularFourthEnergy
    hT hb₀ hb₁ hC.le l hl t ht ht₀ hTime₂ ζ hD₄.le (by simpa only [Nat.cast_ofNat] using hMom₄) Z hZ anchor hMem
  obtain ⟨b,c,H,hb,hb',hH,hMeas,hExit,hF,hEnv⟩ :=
    exists_crossoverBulkNormalizedScalarFactor_joint (k:=k)
      hδ hδ₁ a a₀ ha hA hBulk r l hr hl hl₀ hRat hK ν anchor hAnchor Z hZ hClosed
      hB hD₀ hY₂ hEner₂ hY₄ hEner₄ hTrace c₀ hCompact
  have hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) ε ζ Z :=
    ⟨(fun u hu ↦ (hLog u (hu.trans_le hεe)).1),hTr,⟨b₀,C,hb₀,hb₁,hC,hMem⟩,
      ⟨e,hεe,hHerm,fun u hu ↦ (hLog u hu).2,hZero,hNormSmall⟩⟩
  refine ⟨ε,ζ,Z,D,b,c,H,hε,hζ,hZ,hChart,hD,hb,hb',hH,hAmp,hw,hW₂,?_,hMeas,hExit,hF,hEnv⟩
  intro A hA₀
  exact exists_eventually_lintegral_exp_crossoverBulkDecodedAngularEnergy_le (k:=k)
    hT hb₀ hb₁ hC.le hA₀ l hl t ht ht₀ hTime₂ ζ hHerm
    (fun u hu ↦ (hLog u hu).2) hZero hNormSmall Z anchor hMem

theorem exists_crossoverBulkHeatNormalizedScalarFactor
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := ((r n+1:ℕ):ℝ)
    let t n := crossoverBulkCompactHeatStep (W n) (‖a n‖^2)
    let S := (3:ℝ)/(2*(1-‖a₀‖^2))
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n)).PosDef)
      (anchor : ∀ n,(J[l n]→G)→G), (∀ n,Measurable (anchor n)) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    ∃ (ε : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (D : ℝ)
      (b : ℕ→ℝ) (c : ℂ) (H : ℝ),
      0<ε ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧ 0≤D ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0≤H ∧
      let U n (x : J[l n]→G) := crossoverCompactChartLogAmplitude (t n) (W n) (‖a n‖^2)
        (Z n x) (ζ ∘ x) x
      let K n : Set (J[l n]→G) := {x | ∀ i,ginibreAngularStepEnergy (x i)<ε}
      let w n := (K n).indicator (Real.exp ∘ U n)
      let B n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      let E n := (J[l n]→M)×((J[l n]→G)×(Fin (l n)→X))
      let radius (n : ℕ) (z : E n) := crossoverBulkPhysicalChartSize (k:=k)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (crossoverCenterPhysicalAngularLog (anchor n z.2.1) (Z n z.2.1))
      let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
      CrossoverTendstoInProbability ν U (crossoverCompactLogAmplitudeLimit (k+1) (τ*S) S (‖a₀‖^2)) ∧
      (∀ n,Measurable (w n)) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧ (∫ x,(w n x)^2 ∂ν n)≤D) ∧
      (∀ A : ℝ,0≤A → ∃ C>0,∀ᶠ n in atTop,
        (∫⁻ x,ENNReal.ofReal (Real.exp (A*∑ i,‖crossoverCenterPhysicalAngularLog
          (anchor n x) (Z n x) i‖^2)) ∂ν n)≤ENNReal.ofReal C) ∧
      (∀ n,MeasurableSet (B n)) ∧ Tendsto (fun n ↦ (ρ n).real (B n)ᶜ) atTop (𝓝 0) ∧
      (∀ e>0,Tendsto (fun n ↦ (ρ n).real {z | e<‖(B n).indicator (f n) z-Complex.exp c‖}) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop,∀ z∈B n,‖f n z‖≤Real.exp (H*∑ i,(radius n z i)^2)) := by
  intro l W t S ν μ hK anchor hAnchor κ ρ
  obtain ⟨ε,ζ,Z,D,b,c,H,hε,hζ,hZ,_,hD,hb,hb₀,hH,hRest⟩ :=
    exists_crossoverBulkHeatNormalizedScalarFactor_with_chart (k:=k) hδ hδ₁ hτ a a₀ ha hA
      hBulk r L hr hL hRatio hK anchor hAnchor
  exact ⟨ε,ζ,Z,D,b,c,H,hε,hζ,hZ,hD,hb,hb₀,hH,hRest⟩

end NHBandPoisson
