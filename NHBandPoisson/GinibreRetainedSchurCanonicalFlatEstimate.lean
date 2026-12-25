module

public import NHBandPoisson.GinibreRetainedSchurFlatEstimate
public import NHBandPoisson.GinibrePhysicalGramSimplexAlignment

/-! The retained Schur estimate uses the canonical amplitudes of the
exact simplex and tangent representations. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R[" k "," l "]" => (J[l] → M[k])
local notation "U[" k "," l "]" => (J[l] → G[k])
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) F[k] ℂ
local notation "P[" k "," l "]" => Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ
local notation "T[" k "]" => FlagLowerEntry (k+1)

set_option maxHeartbeats 7000000 in
theorem exists_lintegral_ginibreRetainedSchurCanonicalFlatEstimate {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ)
    {R₁ : ℝ} (hR₁ : 0≤R₁) :
    ∃ d : ℝ, 0<d ∧ ∀ {Aτ D B R₀ AHeight AWind R₂ : ℝ},
      0<Aτ → 0<D → 0≤B → 0≤R₀ → 0≤AHeight → 0≤AWind →
    ∃ (ε₀ η : ℝ) (W₀ : ℕ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
    ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε τ : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → 0<τ → (l+1:ℝ)/W≤η →
      (l+1:ℝ)*τ≤Aτ*((l+1:ℝ)/W) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k] → ℂ, (∀ i, ‖z i‖≤1) →
      ∀ {ρ : ℝ}, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      (l+1:ℝ)*ρ≤R₀*Real.sqrt ((l+1:ℝ)/W) →
      let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
      z₀≤R₂ →
      ∀ {b : ℝ}, 0<b → ∀ v : U[k,l] → ℝ, Measurable v →
      ∀ ξ : U[k,l] → R[k,l], Measurable ξ → ∀ hξ : ∀ y i, (ξ y i).IsHermitian,
      (∀ y i, ginibreMatrixOperatorNorm (ξ y i)≤d) →
      (∀ y, (∑ i, (ginibreMatrixOperatorNorm (ξ y i))^2)≤D*ginibreTotalStepEnergy y) →
      let γ (y : U[k,l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hξ y i)
      Measurable γ →
      let ω := ginibreSpectralHeatBridge (k+1) τ l
      let S : Set U[k,l] := {y | ∀ i, ginibreAngularStepEnergy (y i)<b}
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
      (∫⁻ y, (w y)^2 ∂ω)≤ENNReal.ofReal B →
      (∀ᵐ y ∂ω.restrict S, ginibreOrderedFinProduct (γ y)=1) →
      let h := (l+1:ℝ)/W
      eLpNorm (fun y ↦ ginibreHeatPrefixMaximum (γ y)) 4 (ω.restrict S)≤
        ENNReal.ofReal (AHeight*Real.sqrt h) →
      ω.restrict S {y | (∑ i, (ξ y i).trace.re)≠0}≤ENNReal.ofReal (AWind*h^2) →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      let m := μ.prod (ν.prod (ω.withDensity w))
      let Ω := X[k,l]×R[k,l]×U[k,l]
      ∀ a₀ : Ω → G[k], Measurable a₀ →
      let Y (x : Ω) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      ∀ (Z : M[k]) (σ : ℝ),
      σ^2=((l+1:ℝ)*W)⁻¹ → ginibreHilbertSchmidtSq Z≤R₁ →
      Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      let B (x : Ω) := ginibreNormalizeSchurMassField
        (anchoredConeField (ginibreFrameClosedAnchoredReadout x.1))
      let Q (x : Ω) := ginibreGramBlockAmplitude (B x)
      let Qperp (x : Ω) := ginibreGramBlockComplement (B x)
      let R (x : Ω) (i : J[l]) := x.2.1 i-ginibreRingRadialShift z (Y x) i
      let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
      let T (t : T[k] → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
      let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card T[k])
      (∫⁻ x : Ω, ENNReal.ofReal ‖(c:ℂ)*(∫ t : T[k] → ℂ,
        (ginibreRingPhysicalSchurTriangularWeight x.1 a z W t:ℂ)*
          (ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) (Q x) (Qperp x) (R x) (Y x)/Δ))-
        (Real.exp (-z₀):ℂ)‖ ∂m)≤C*(ENNReal.ofReal h)^(1/2:ℝ) := by
  obtain ⟨d,hd,H₀⟩ := exists_lintegral_ginibreRetainedSchurFlatEstimate hδ hδ' k hR₁
  refine ⟨d,hd,?_⟩
  intro Aτ D B R₀ AHeight AWind R₂ hAτ hD hB hR₀ hAH hAW
  obtain ⟨ε₀,η,W₀,C,hε₀,hη,hC,H⟩ := H₀ (R₂:=R₂) hAτ hD hB hR₀ hAH hAW
  refine ⟨ε₀,η,W₀,C,hε₀,hη,hC,?_⟩
  intro l W hL hW₀ hW q ε τ hq hBulk hε hCut hτ hRatio hτR a ha z hz ρ hρ hρd hOff hρr z₀ hz₀ b hb v hv ξ hmξ
    hξ hAngle hEnergy γ hγ ω S w hw hClose h hHeight hWind μ ν m Ω a₀ ha₀ Y Z σ hσ hZ hDiag B Q Qperp R Δ T c
  exact H hL hW₀ hW hq hBulk hε hCut hτ hRatio hτR a ha z hz hρ hρd hOff hρr hz₀ hb v hv ξ hmξ
    hξ hAngle hEnergy hγ hw hClose hHeight hWind a₀ ha₀ Q Qperp Z σ hσ hZ hDiag
    (fun x ↦ ginibreCanonicalConeFrame_aligned x.1)

end NHBandPoisson
