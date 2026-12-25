module

public import NHBandPoisson.CrossoverCompactClosedAngularPressure
public import NHBandPoisson.GinibreUnitaryHeatScale

/-! Normalizing the compact chart by its additive tangent return
retains the compact heat kernel return factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

def crossoverCompactTangentReturnFactor (k : ℕ) (T : ℝ) : ℝ :=
  ginibreFlatCompactVolumeConstant k*(2*Real.pi*T)^((k:ℝ)^2/2)*
    ginibreUnitarySpectralHeatPeak k T

theorem crossoverCompactTangentReturnFactor_eq_heatRatio (k : ℕ) {T : ℝ} (hT : 0<T) :
    crossoverCompactTangentReturnFactor k T=
      ginibreUnitarySpectralHeatPeak k T/ginibreHeatGaussianPrefactor k T := by
  rw [ginibreHeatGaussianPrefactor_eq_haarVolume k T hT,div_inv_eq_mul,crossoverCompactTangentReturnFactor,mul_comm]

theorem tendsto_crossoverCompactTangentReturnFactor (k : ℕ) {T : ℝ} (hT : 0<T)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 T)) :
    Tendsto (fun n ↦ crossoverCompactTangentReturnFactor k (s n))
      atTop (𝓝 (crossoverCompactTangentReturnFactor k T)) := by
  let U := ComplexUnitary (Fin k)
  have h := (continuousAt_ginibreUnitaryHeatReal_joint k (T,(1:U)) hT).tendsto.comp
    (hs.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:U)) atTop (𝓝 1)))
  have hPeakEq (r : ℝ) (hr : 0<r) : ginibreUnitaryHeatReal k r (1:U)=ginibreUnitarySpectralHeatPeak k r := by
    rw [ginibreUnitaryHeatReal,ginibreUnitarySpectralHeat_one r hr,Complex.ofReal_re]
  rw [hPeakEq T hT] at h
  have hPeak : Tendsto (fun n ↦ ginibreUnitarySpectralHeatPeak k (s n)) atTop
      (𝓝 (ginibreUnitarySpectralHeatPeak k T)) := by
    refine h.congr' ?_
    filter_upwards [hs.eventually_const_lt hT] with n hn
    exact hPeakEq (s n) hn
  have hScale := ((Real.continuous_rpow_const (show 0≤(k:ℝ)^2/2 by positivity)).continuousAt.tendsto.comp
    (hs.const_mul (2*Real.pi))).const_mul (ginibreFlatCompactVolumeConstant k)
  exact hScale.mul hPeak

theorem tendsto_crossoverCompactTangentNormalizedAngularTest
    (k : ℕ) {T : ℝ} (hT : 0<T) (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 T))
    (hs₀ : ∀ᶠ n in atTop,0<s n) (d : ℕ→ℝ) (I : ℕ→ℂ) {C : ℂ}
    (h : Tendsto (fun n ↦ ((d n/ginibreUnitarySpectralHeatPeak k (s n):ℝ):ℂ)*I n) atTop (𝓝 C)) :
    Tendsto (fun n ↦ ((d n/ginibreHeatGaussianPrefactor k (s n):ℝ):ℂ)*I n) atTop
      (𝓝 ((crossoverCompactTangentReturnFactor k T:ℂ)*C)) := by
  have hR := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_crossoverCompactTangentReturnFactor k hT s hs)
  refine (hR.mul h).congr' ?_
  filter_upwards [hs₀] with n hn
  change ((crossoverCompactTangentReturnFactor k (s n):ℝ):ℂ)*
    (((d n/ginibreUnitarySpectralHeatPeak k (s n):ℝ):ℂ)*I n)=_
  have hP := (ginibreUnitarySpectralHeatPeak_pos k (s n) hn).ne'
  have hF := (ginibreHeatGaussianPrefactor_pos k (s n) hn).ne'
  rw [crossoverCompactTangentReturnFactor_eq_heatRatio k hn,← mul_assoc,← Complex.ofReal_mul]
  have he : (ginibreUnitarySpectralHeatPeak k (s n)/ginibreHeatGaussianPrefactor k (s n))*
      (d n/ginibreUnitarySpectralHeatPeak k (s n))=d n/ginibreHeatGaussianPrefactor k (s n) := by field_simp
  rw [he]

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

set_option maxHeartbeats 6800000 in
theorem exists_tendsto_crossoverCompactTangentNormalizedClosedAngularChartTests_with_pressure
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    let p n := (finRotate (l n+1)).symm
    let b n := ginibreAngularIncrementWeight (q n)
    let X n := ginibreCyclicCoordinateTransfer (k:=k) (p n) (b n) (1-b n)
    let E n := @ginibreProductExponential k (Fin (l n+1)) _
    let D n := crossoverCompactCyclicLinearJacobian k (l n) (q n)*
      (ginibreHeatGaussianPrefactor k (t n))^(l n+1)
    let a n := ginibreHeatGaussianPrefactor k ((l n+1:ℝ)*t n)
    ∃ (R ε₀ : ℝ) (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),0<R ∧ 0<ε₀ ∧
      (q₀=0 → crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2=
        τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : BoundedContinuousFunction Path[k] ℂ,
      let U n := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l n+1)) R
      ∃ F : ∀ n,(Fin (l n+1)→G[k])→ℂ,
        (∀ n,Continuous (F n) ∧ (F n).support⊆E n '' U n) ∧
        (∀ n (v : V[k,l n]),v∈U n →
          F n (E n v)=(ginibreAngularHeatCutoff ε (E n (X n v)):ℂ)*
            Complex.exp (ginibreCyclicOrdinaryAngularAction (p n) (W n) (q n) (ginibreCyclicCoordinateMatrix v))*
            f (crossoverCompactBridgeInterpolatedPath (l n) (E n v))) ∧
        Tendsto (fun n ↦ ((D n/a n:ℝ):ℂ)*
          (∫ x : Fin (l n)→G[k],F n (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin (l n) ↦ H[k])))
          atTop (𝓝 ((crossoverCompactTangentReturnFactor k T:ℂ)*((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
            (∫ u,f u ∂(B:Measure Path[k]))))) := by
  intro l T S hT p b X E D a
  obtain ⟨R,ε₀,σ,B,hR,hε₀,hPressure,hBridge,hTests⟩ :=
    exists_tendsto_crossoverCompactClosedAngularChartTests_with_pressure k hk hqMax₀ hqMax₁ hq₀ hτ
      q hq hRange L hL t W ht ht₀ hW hScale hRatio
  refine ⟨R,ε₀,σ,B,hR,hε₀,hPressure,hBridge,?_⟩
  let s n := (l n+1:ℝ)*t n
  have hTime : Tendsto s atTop (𝓝 T) := by
    let δ := 1-qMax
    have hδ : 0<δ := sub_pos.mpr hqMax₁
    have hq₀' : q₀≤1-δ := by dsimp only [δ]; linarith [hq₀.2]
    have hRange' : ∀ᶠ n in atTop,q n≤1-δ :=
      Eventually.of_forall fun n ↦ by dsimp only [δ]; linarith [(hRange n).2]
    have h := tendsto_crossoverCompactCriticalHeatTime hδ hq₀' q hq hRange'
      t (fun n ↦ 1+L n+1) W hW (Eventually.of_forall hScale) hRatio
    exact h.congr fun n ↦ by dsimp only [s,l]; push_cast; ring
  intro ε he hle f U
  obtain ⟨F,hF,hOn,hLimit⟩ := hTests ε he hle f
  refine ⟨F,hF,hOn,?_⟩
  exact tendsto_crossoverCompactTangentNormalizedAngularTest k hT s hTime
    (Eventually.of_forall fun n ↦ mul_pos (by positivity) (ht n)) D
    (fun n ↦ ∫ x : Fin (l n)→G[k],F n (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin (l n) ↦ H[k]))
    hLimit

theorem exists_tendsto_crossoverCompactTangentNormalizedClosedAngularChartTests
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    let p n := (finRotate (l n+1)).symm
    let b n := ginibreAngularIncrementWeight (q n)
    let X n := ginibreCyclicCoordinateTransfer (k:=k) (p n) (b n) (1-b n)
    let E n := @ginibreProductExponential k (Fin (l n+1)) _
    let D n := crossoverCompactCyclicLinearJacobian k (l n) (q n)*
      (ginibreHeatGaussianPrefactor k (t n))^(l n+1)
    let a n := ginibreHeatGaussianPrefactor k ((l n+1:ℝ)*t n)
    ∃ (R ε₀ : ℝ) (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),0<R ∧ 0<ε₀ ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : BoundedContinuousFunction Path[k] ℂ,
      let U n := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l n+1)) R
      ∃ F : ∀ n,(Fin (l n+1)→G[k])→ℂ,
        (∀ n,Continuous (F n) ∧ (F n).support⊆E n '' U n) ∧
        (∀ n (v : V[k,l n]),v∈U n →
          F n (E n v)=(ginibreAngularHeatCutoff ε (E n (X n v)):ℂ)*
            Complex.exp (ginibreCyclicOrdinaryAngularAction (p n) (W n) (q n) (ginibreCyclicCoordinateMatrix v))*
            f (crossoverCompactBridgeInterpolatedPath (l n) (E n v))) ∧
        Tendsto (fun n ↦ ((D n/a n:ℝ):ℂ)*
          (∫ x : Fin (l n)→G[k],F n (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin (l n) ↦ H[k])))
          atTop (𝓝 ((crossoverCompactTangentReturnFactor k T:ℂ)*((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
            (∫ u,f u ∂(B:Measure Path[k]))))) := by
  intro l T S hT p b X E D a
  obtain ⟨R,ε₀,σ,B,hR,hε₀,_,hBridge,h⟩ :=
    exists_tendsto_crossoverCompactTangentNormalizedClosedAngularChartTests_with_pressure k hk hqMax₀ hqMax₁ hq₀ hτ
      q hq hRange L hL t W ht ht₀ hW hScale hRatio
  exact ⟨R,ε₀,σ,B,hR,hε₀,hBridge,h⟩

end NHBandPoisson
