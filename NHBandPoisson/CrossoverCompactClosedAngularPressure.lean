module

public import NHBandPoisson.CrossoverCompactAngularBridgeIntegral
public import NHBandPoisson.CrossoverCompactBridgePressure
public import NHBandPoisson.GinibreClosedAngularCutoffTransport

/-! The normalized integral on the original closed angular chart has
the compact Brownian bridge limit under the smooth angular cutoff. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

theorem continuous_ginibreGroupIntervalProduct {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (L a b : ℕ) :
    Continuous (fun x : Fin L→G ↦ ginibreGroupIntervalProduct x a b) := by
  by_cases h : b≤L
  · simp only [ginibreGroupIntervalProduct,dite_eq_left h]
    exact (continuous_ginibreOrderedFinProduct (b-a)).comp
      (continuous_pi fun i ↦ continuous_apply (ginibreIntervalSite h i))
  · simp only [ginibreGroupIntervalProduct,dite_eq_right h]
    exact continuous_const

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

theorem continuous_crossoverCompactBridgeInterpolatedPath (k l : ℕ) :
    Continuous (crossoverCompactBridgeInterpolatedPath (k:=k) l) := by
  exact (continuous_crossoverLatticeInterpolatedPath l).comp (continuous_pi fun i ↦
    (continuous_crossoverCompactUnitaryEmbedding k).comp
      (continuous_ginibreGroupIntervalProduct (l+1) 0 i.val))

theorem ginibreCyclicCoordinateEncode_matrix {k l : ℕ} (X : V[k,l]) :
    ginibreCyclicCoordinateEncode (ginibreCyclicCoordinateMatrix X)=X := by
  funext i
  exact congrFun (ginibreHermitianCoordinateReadout_leftInverse k (ginibreAngularCoordinateSlice k i.1 X)) i.2

set_option maxHeartbeats 18000000 in
theorem exists_tendsto_crossoverCompactClosedAngularChartTests_with_pressure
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
    let a n := ginibreUnitarySpectralHeatPeak k ((l n+1:ℝ)*t n)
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
          atTop (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
            (∫ u,f u ∂(B:Measure Path[k])))) := by
  intro l T S hT p b X E D a
  obtain ⟨R,_,hR,_,_,hTransport⟩ :=
    exists_ginibreClosedAngularTestTransport k hk hqMax₀ hqMax₁ zero_lt_one
  obtain ⟨ε₀,ζ,Y,σ,B,hε₀,hζ,hHerm,hYM,hLog,hTr,hNorm,hPhys,hPos,hPressure,hBridge,hTests⟩ :=
    exists_tendsto_crossoverCompactBridge_weightedPathTests_on_radius_with_pressure k hk hqMax₀ hqMax₁ hq₀ hτ
      (half_pos hR) q hq hRange L hL t W ht ht₀ hW hScale hRatio
  refine ⟨R,ε₀,σ,B,hR,hε₀,hPressure,hBridge,?_⟩
  intro ε hε hεε f U
  let mark n (u : Fin (l n+1)→G[k]) := f (crossoverCompactBridgeInterpolatedPath (l n) u)
  let cut n : (Fin (l n+1)→G[k])→ℝ := ginibreAngularHeatCutoff ε
  let ξ n (u : Fin (l n+1)→G[k]) := ginibreCyclicCoordinateMatrix (Y n u)
  have hMark (n : ℕ) : Continuous (mark n) := f.continuous.comp (continuous_crossoverCompactBridgeInterpolatedPath k _)
  have hCut (n : ℕ) : Continuous (cut n) := continuous_ginibreAngularHeatCutoff ε
  have hZero (n : ℕ) (u : Fin (l n+1)→G[k]) (h : ∃ i,ε≤ginibreAngularStepEnergy (u i)) :
      cut n u=0 := by
    obtain ⟨i,hi⟩ := h
    exact ginibreAngularHeatCutoff_eq_zero hε u i hi
  have hAll (n : ℕ) :=
    ((hTransport (l n) (q n) (hRange n)).2.2.2 ε ζ hHerm
      (fun u hu ↦ (hLog u (hu.trans_le hεε)).2) (ξ n)
      (fun u i ↦ ⟨isHermitian_ginibreCyclicCoordinateMatrix (Y n u) i,hNorm n u i⟩) (hPhys n)).2
      (W n) (cut n) (hCut n) (hZero n) (mark n) (hMark n).continuousOn
  choose F H hF hH hFS hFOn hHOn hFInt using hAll
  refine ⟨F,fun n ↦ ⟨hF n,hFS n⟩,hFOn,?_⟩
  let ν n := ginibreSpectralHeatBridge k (t n) (l n)
  let Z n (u : Fin (l n+1)→G[k]) :=
    crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Y n u) (ζ ∘ u) u
  let φ n (u : Fin (l n+1)→G[k]) := (ginibreCyclicOrdinaryAngularAction (p n) (W n) (q n) (ξ n u)).im
  let M n (u : Fin (l n+1)→G[k]) := mark n (E n (Y n u))
  let I n := ∫ u,(cut n u:ℂ)*((Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u))*M n u ∂ν n
  have hM (n : ℕ) : Measurable (M n) := (hMark n).measurable.comp
    (continuous_ginibreProductExponential.measurable.comp (hYM n))
  have hLimit : Tendsto I
      atTop (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
        (∫ u,f u ∂(B:Measure Path[k])))) := (hTests ε hε hεε f).2.2
  refine hLimit.congr' ?_
  filter_upwards [hPos] with n hn
  have hTransfer := integral_ginibreClosedAngularChart_eq_crossoverCompactBridge
    (ht n) (hRange n).1 ((hRange n).2.trans_lt hqMax₁) (W n) ζ (Y n) (cut n) (M n) (F n)
    hζ (hYM n) (hCut n).measurable (hM n) (hTr n) (fun u hu ↦ ?_) ?_
  · have hD : 0<D n := mul_pos (crossoverCompactCyclicLinearJacobian_pos
      (hRange n).1 ((hRange n).2.trans_lt hqMax₁)) (pow_pos (ginibreHeatGaussianPrefactor_pos k (t n) (ht n)) _)
    have hA : 0<a n := ginibreUnitarySpectralHeatPeak_pos k _ (mul_pos (by positivity) (ht n))
    have hTransfer' : (∫ x : Fin (l n)→G[k],F n (ginibreClosedIncrements x)
        ∂Measure.pi (fun _ : Fin (l n) ↦ H[k]))=((a n/D n:ℝ):ℂ)*I n := hTransfer
    have hFactor : (D n/a n)*(a n/D n)=1 := by field_simp
    rw [hTransfer',← mul_assoc,← Complex.ofReal_mul,hFactor,Complex.ofReal_one,one_mul]
  · apply hn u
    intro i
    by_contra h
    exact hu (hZero n u ⟨i,hεε.trans (le_of_not_gt h)⟩)
  · rw [hFInt n]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      have h := hHOn n (ginibreClosedIncrements x)
      dsimp only at h
      rw [ginibreCyclicCoordinateEncode_matrix] at h
      exact h

theorem exists_tendsto_crossoverCompactClosedAngularChartTests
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
    let a n := ginibreUnitarySpectralHeatPeak k ((l n+1:ℝ)*t n)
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
          atTop (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
            (∫ u,f u ∂(B:Measure Path[k])))) := by
  intro l T S hT p b X E D a
  obtain ⟨R,ε₀,σ,B,hR,hε₀,_,hBridge,h⟩ :=
    exists_tendsto_crossoverCompactClosedAngularChartTests_with_pressure k hk hqMax₀ hqMax₁ hq₀ hτ
      q hq hRange L hL t W ht ht₀ hW hScale hRatio
  exact ⟨R,ε₀,σ,B,hR,hε₀,hBridge,h⟩

end NHBandPoisson
