module

public import NHBandPoisson.GinibreRetainedDenseHaarOrbital
public import NHBandPoisson.GinibreNormalizedGramClipping
public import NHBandPoisson.GinibreSimplexAnchoredField

/-! The retained density estimate on a positive Gram chart that can
be imposed directly on the original Haar flag. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "," l "]" => (J[l]→ComplexUnitary F[k])
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def ginibreTangentGramIncrementChart (k l : ℕ) (r : ℝ) : Set X[k,l] :=
  (fun x ↦ ginibreNormalizeSchurMassField
    (anchoredConeField (ginibreFrameClosedAnchoredReadout x))) ⁻¹' ginibreGramIncrementChart k l r

theorem measurableSet_ginibreTangentGramIncrementChart (k l : ℕ) (r : ℝ) :
    MeasurableSet (ginibreTangentGramIncrementChart k l r) :=
  ((measurable_ginibreNormalizeSchurMassField.comp measurable_anchoredSchurConeField).comp
    measurable_ginibreFrameClosedAnchoredReadout) (measurableSet_ginibreGramIncrementChart r)

set_option maxHeartbeats 6300000 in
theorem exists_ginibreDenseGramOrbitalEstimate {δ V Θ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) (hΘ : 0<Θ) :
    ∃ (d r η θ C : ℝ) (W₀ : ℕ),0<d ∧ 0<r ∧ 0<η ∧ 0<θ ∧ 0<C ∧
    ∀ {l n : ℕ},3≤l+1 →
      let W : ℕ := k+1+n
      let h := (l+1:ℝ)/W
      W₀≤W → h≤η →
      ∀ a : ℂ,δ≤1-‖a‖^2 → ∀ u : F[k]→ℂ,‖u‖≤V →
      let q := ‖a‖^2
      let z (i : F[k]) := crossoverMicroscopicTestPoint (l+1) W a (u i)
      let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
      let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
      let U := (ginibreFlatCompactNormalization (l+1) (k+1) n).re
      let Δ := ginibreTangentFourierDeterminant l q
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict
        (ginibreTangentGramIncrementChart k l r)
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube (k:=k) (l:=l) d)
      let H := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
      let μν := μ.prod ν
      let Ω := (X[k,l]×(J[l]→M[k]))×U[k,l]
      P≠⊤ ∧ 0<G ∧ 0<U ∧ ∃ χ : U[k,l]→ℝ,Measurable χ ∧ (∀ Y,χ Y∈Icc (0:ℝ) 1) ∧
      (∀ Y ∉ ginibreAngularFieldFailure θ,χ Y=1) ∧
      (∀ Y ∈ ginibreAngularFieldFailure Θ,χ Y=0) ∧
      let f (x : Ω) :=
        (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*
          Complex.exp (ginibreCenteredMicroscopicTrace a u W x.2)*
          ginibreCanonicalShiftedSchurIntegral a z W x.1.1 x.1.2 x.2
      Integrable f (μν.prod H) ∧
      ‖(((P.toReal/G)*(1/U)*Δ^((k+1)*(k+1)):ℝ):ℂ)*(∫ x,f x ∂μν.prod H)-
        ((μν.real univ:ℝ):ℂ)*ginibreOrbitalDiagonalIntegral u‖≤C*Real.sqrt h := by
  obtain ⟨d,ε,η,θ,C,W₀,hd,hε,hη,hθ,hC,H⟩ :=
    exists_ginibreRetainedDenseHaarOrbitalEstimate hδ hδ' hV k hΘ
  obtain ⟨r,hr,hR⟩ := exists_ginibreFrameNormalizedGram_incrementChart_subset_clippingBox hε k
  refine ⟨d,r,η,θ,C,W₀,hd,hr,hη,hθ,hC,?_⟩
  intro l n hL W h hW hh a ha u hu
  let A := ginibreTangentGramIncrementChart k l r
  have hA : A⊆ginibreFrameClippingBox (k:=k) (n:=l) ε :=
    fun _ hx ↦ hR l _ hx
  have h := H (n:=n) hL hW hh hε le_rfl a ha u hu A
  dsimp only at h
  rwa [Measure.restrict_restrict_of_subset hA] at h

end NHBandPoisson
