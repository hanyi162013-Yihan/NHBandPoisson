module

public import NHBandPoisson.GinibreScalarReferenceError
public import NHBandPoisson.GinibreScalarDecodedAngularChart

/-! The scalar determinant estimate and the angular transport identity
hold for the same decoded retained chart. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin (k+1))
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R[" k "," l "]" => (Fin (l+1) → M[k])
local notation "U[" k "," l "]" => (Fin (l+1) → G[k])

set_option maxHeartbeats 6000000 in
theorem exists_ginibreScalarRetainedChart_moment
    {δ R₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hR₀ : 0≤R₀) (k j : ℕ) :
    ∃ W₀ : ℕ, ∃ d R b ε₀ η : ℝ, ∃ C₀ : ℝ≥0∞,
      0<d ∧ 0<R ∧ 0<b ∧ 0<ε₀ ∧ 0<η ∧ C₀≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤η →
      ∀ ε : ℝ, 0<ε → ε≤ε₀ → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ z : Fin (k+1) → ℂ, (∀ i, ‖z i‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      (l+1:ℝ)*ρ≤R₀*Real.sqrt ((l+1:ℝ)/W) →
      let q := ‖a‖^2
      let τ := 3/(2*(W:ℝ)*(1-q))
      let t := (l+1:ℝ)*τ
      let h := (l+1:ℝ)/W
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k+1) p β₀ β₁
      let E := @ginibreProductExponential (k+1) (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k+1) (J:=Fin (l+1)) R
      let a₀ := (β₁^(l+1)-(-β₀)^(l+1))^((k+1)*(k+1))
      let ω := ginibreSpectralHeatBridge (k+1) τ l
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      ∃ (ξ : U[k,l] → R[k,l]) (v ψ : U[k,l] → ℝ) (hξH : ∀ x i, (ξ x i).IsHermitian),
        Measurable ξ ∧ Measurable v ∧ Measurable ψ ∧
        let γ (x : U[k,l]) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hξH x i)
        let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
        let m := μ.prod (ν.prod (ω.withDensity w))
        let M (x : U[k,l]) := (ginibreAngularHeatCutoff b x:ℂ)*ginibreComplexAngularMultiplier (v x) (ψ x)
        (∀ U₀ : X[k,l]×R[k,l]×U[k,l] → G[k],
          (∫⁻ x : X[k,l]×R[k,l]×U[k,l], ENNReal.ofReal
            (‖ginibreRingClosedScalarNormalized a z x.1 x.2.1
              (ginibreClosedHeightReadout (U₀ x) (γ x.2.2))-1‖^(2*(j+1))) ∂m)≤C₀*(ENNReal.ofReal h)^(j+1)) ∧
        ∀ mark : U[k,l] → ℂ, ContinuousOn mark (E '' S) →
        ∃ F : U[k,l] → ℂ, Continuous F ∧ F.support⊆E '' S ∧
          (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff b (E (A x)):ℂ)*
            Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))*mark (E x)) ∧
          (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
            (ginibreUnitarySpectralHeatPeak (k+1) t/(a₀*(ginibreHeatGaussianPrefactor (k+1) τ)^(l+1)):ℝ)*
              (∫ x, M x*mark (E (ginibreCyclicCoordinateEncode (ξ x))) ∂ω) := by
  obtain ⟨d,hd,Hscalar⟩ := exists_lintegral_ginibreScalarReference_normalized_error hδ hδ' k j
  let p := 2*(j+1)
  obtain ⟨R,b,T,D,B,AHeight,AWind,_,hR,_,hb,hT,hD,hB,hAH,hAW,_,H⟩ :=
    exists_ginibreScalarDecodedAngularChart (k+1) (by omega) p (by unfold p; omega) hδ hδ' hd
  let Aτ := 3/(2*δ)
  have hAτ : 0<Aτ := by unfold Aτ; positivity
  obtain ⟨W₀,ε₀,t₀,C₀,hε₀,ht₀,hC₀,Herr⟩ := Hscalar hAτ hD hB.le hAH.le hAW.le hR₀
  let η := min t₀ (T/Aτ)
  refine ⟨W₀,d,R,b,ε₀,η,C₀,hd,hR,hb,hε₀,lt_min ht₀ (div_pos hT hAτ),hC₀,?_⟩
  intro l W hL hW₀ hW hh ε hε hε' a ha z hz ρ hρ hρd hOff hρ' q τ t h prev β₀ β₁ A E S a₀ ω μ ν
  have hq : q∈Icc (0:ℝ) (1-δ) := by
    exact ⟨sq_nonneg _,by unfold q; linarith only [ha]⟩
  have hδq : δ≤1-q := ha
  have hWreal : 0<(W:ℝ) := by exact_mod_cast hW
  have hqpos : 0<1-q := hδ.trans_le hδq
  have hτ : 0<τ := by unfold τ; positivity
  have hτW : τ≤Aτ/W := by
    have hden : 2*δ≤2*(1-q) := by linarith only [hδq]
    have hdiv : (3:ℝ)/(2*(1-q))≤3/(2*δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have he : τ=(3/(2*(1-q)))/W := by unfold τ; rw [div_div]; congr 1; ring
    rw [he]
    exact div_le_div_of_nonneg_right hdiv hWreal.le
  have htA : t≤Aτ*h := by
    have hLreal : 0≤(l+1:ℝ) := by positivity
    calc
      t ≤ (l+1:ℝ)*(Aτ/W) := mul_le_mul_of_nonneg_left hτW hLreal
      _ = Aτ*h := by unfold h; ring
  have htT : t≤T := htA.trans (by
    rw [mul_comm]
    exact (le_div_iff₀ hAτ).mp (hh.trans (min_le_right _ _)))
  obtain ⟨ξ,v,ψ,hHerm,hξ,hv,hψ,hsmall,hEnergy,hγ,hClosure,hw₂,hHeight,hWind,_,_,_,hTest⟩ :=
    H l (by omega) q hq W hWreal htT
  refine ⟨ξ,v,ψ,hHerm,hξ,hv,hψ,?_,hTest⟩
  intro U₀
  exact Herr hL hW₀ hW q hq.1 hq.2 ε hε hε' τ hτ (hh.trans (min_le_left _ _)) htA
    a ha z hz ρ hρ hρd hOff hρ' b hb v hv ξ hξ hHerm hsmall hEnergy hγ hw₂ hClosure hHeight hWind U₀

end NHBandPoisson
