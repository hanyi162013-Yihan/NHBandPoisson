module

public import NHBandPoisson.CrossoverCriticalRankTwoShiftedSchur

/-! Exact complex Fubini and a uniform Schur-energy truncation
for the translated rank-two angular multiplier at critical aspect. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => (J[l]→G)
local notation "X[" l "]" => (GinibreHermitianComponent 2→RingIncrements (l+1))
local notation "S[" l "]" => (J[l]→M)
local notation "Ω[" l "]" => (X[l]×S[l]×Y[l])
local notation "T" => (FlagLowerEntry 2→ℂ)
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

set_option maxHeartbeats 8300000 in
theorem exists_crossoverCriticalRankTwo_shifted_schur_fubini
    (l W : ℕ→ℕ) (a : ℕ→ℂ) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hτ : 0<τ) (hq₀ : 0≤q₀)
    (hBulk : ∀ n,δ≤1-‖a n‖^2) (hQ : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let t n := ((W n:ℝ)*(2*(1-q n)/3))⁻¹
    let z n (i : F) := crossoverMicroscopicTestPoint (l n+1:ℝ) (W n:ℝ) (a n) (d i)
    ∃ (b ε r₀ : ℝ) (ζ : G→M) (X : ∀ n,Y[l n]→V[l n]) (H K : ℝ≥0∞),
      0<b ∧ 0<ε ∧ 0<r₀ ∧ H≠⊤ ∧ K≠⊤ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<b → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (x : Y[l n]),
        let s := (finRotate (l n+1)).symm
        let h := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer s h (1-h) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      let ξ n := crossoverRetainedAngularLog b (X n)
      let γ n (y : Y[l n]) i := ginibreHermitianExponential (ξ n y i)
        (isHermitian_crossoverRetainedAngularLog b (X n) y i)
      let v n (y : Y[l n]) := crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (X n y) (ζ ∘ y) y
      let μ n (A : Set S[l n]) := crossoverCriticalSchurRadialSectorReference
        1 (l n) (W n) (q n) (t n) ε b (v n) A
      let Φ n (y : Y[l n]) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm
        (W n:ℝ) (q n) (ginibreCyclicCoordinateMatrix (X n y))).im
      let U n (y : Y[l n]) (i : J[l n]) := ginibreGroupIntervalProduct (γ n y) 0 i.val
      let w n (y : Y[l n]) := compactPhaseCharacter 1 (Φ n y)*
        Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n:ℝ) (U n y))
      ∀ᶠ n in atTop, ∀ a₀ : Ω[l n]→G, Measurable a₀ →
        let Y₀ (x : Ω[l n]) := ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)
        let c := ((l n+1:ℝ)*(W n:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry 2))
        let A (x : Ω[l n]×T) := w n x.1.2.2*(c:ℂ)*
          ginibreCanonicalShiftedSchurIntegrand (a n) (z n) (W n:ℝ) x.1.1 x.1.2.1 (Y₀ x.1) x.2
        let L (x : Ω[l n]) := w n x.2.2*ginibreCanonicalShiftedSchurIntegral
          (a n) (z n) (W n:ℝ) x.1 x.2.1 (Y₀ x)
        Integrable A ((μ n univ).prod volume) ∧ Integrable L (μ n univ) ∧
        (∫ x,A x ∂(μ n univ).prod volume)=(∫ x,L x ∂μ n univ) ∧
        ∀ r : ℝ,
          let C := {x : Ω[l n]×T | (W n:ℝ)*ginibreRingPhysicalSchurCost x.1.1
            (schurFlagUpperOfSpectral (fun i ↦ z n i-a n) x.2)<r}
          ENNReal.ofReal ‖(∫ x,L x ∂μ n univ)-(∫ x in C,A x ∂(μ n univ).prod volume)‖≤
            ENNReal.ofReal (Real.exp (-r/4))*(K^(1/2:ℝ)*H^(1/2:ℝ)) := by
  intro q t z
  obtain ⟨b,ε,r₀,ζ,X,H,K,E,hE,hb,hε,hr₀,hH,hK,hζ,hX,hLog,hTr,hMw,Hmom⟩ :=
    exists_crossoverCriticalRankTwo_shifted_schur_moments l W a d hd hδ hδ' hτ hq₀ hBulk hQ hL hW hWide hRatio
  refine ⟨b,ε,r₀,ζ,X,H,K,hb,hε,hr₀,hH,hK,hζ,hX,hLog,hTr,?_⟩
  dsimp only at Hmom ⊢
  filter_upwards [Hmom] with n hn a₀ ha₀
  let v (y : Y[l n]) :=
    crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (X n y) (ζ ∘ y) y
  let P := crossoverCriticalSchurRadialSectorReference 1 (l n) (W n) (q n) (t n) ε b v univ
  let ξ (y : Y[l n]) := crossoverRetainedAngularLog b (X n) y
  let γ (y : Y[l n]) (i : J[l n]) :=
    ginibreHermitianExponential (ξ y i) (isHermitian_crossoverRetainedAngularLog b (X n) y i)
  let Φ (y : Y[l n]) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm
    (W n:ℝ) (q n) (ginibreCyclicCoordinateMatrix (X n y))).im
  let Y₀ (x : Ω[l n]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
  let U (y : Y[l n]) (i : J[l n]) := ginibreGroupIntervalProduct (γ y) 0 i.val
  let w (y : Y[l n]) := compactPhaseCharacter 1 (Φ y)*
    Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n:ℝ) (U y))
  let _ : IsFiniteMeasure P := ⟨hn.1.trans_lt (lt_top_iff_ne_top.mpr hH)⟩
  have hY : Measurable Y₀ := (measurable_ginibreClosedHeightReadout (l n)).comp
    (ha₀.prodMk ((measurable_crossoverRetainedAngularIncrements b (hX n)).comp
      (measurable_snd.comp measurable_snd)))
  have hw : Measurable (fun x : Ω[l n] ↦ w x.2.2) := (hMw n).comp (measurable_snd.comp measurable_snd)
  have hMoment (r : ℝ) : (∫⁻ x : Ω[l n],(ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ)
      r x.1 x.2.1 (Y₀ x))^2 ∂P)≤ENNReal.ofReal (Real.exp (-r/2))*H := (hn.2.2 a₀ r).1
  have h := ginibreCanonicalShiftedSchurIntegral_weighted_fubini_of_square_bounds
    P (a n) (z n) (Nat.cast_nonneg (W n)) Prod.fst (fun x : Ω[l n] ↦ x.2.1) Y₀
      (fun x ↦ w x.2.2) measurable_fst (measurable_fst.comp measurable_snd) hY hw
        hH hK hn.2.1 hMoment
  simpa only [P,w,γ,ξ,Φ,U,Y₀,mul_assoc] using h

end NHBandPoisson
