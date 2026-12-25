module

public import NHBandPoisson.GinibreRetainedDenseNormalizedOrbital
public import NHBandPoisson.GinibreRetainedCutoffHaar

/-! The dense-unit retained approximation uses the original product
Haar height law in the finite Schur integral. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "U[" k "," l "]" => (J[l]→G[k])
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral

set_option maxHeartbeats 8300000 in
theorem exists_ginibreRetainedDenseHaarOrbitalEstimate {δ V Θ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) (hΘ : 0<Θ) :
    ∃ (d ε₀ η θ C : ℝ) (W₀ : ℕ),
      0<d ∧ 0<ε₀ ∧ 0<η ∧ 0<θ ∧ 0<C ∧
    ∀ {l n : ℕ}, 3≤l+1 →
      let W : ℕ := k+1+n
      let h := (l+1:ℝ)/W
      W₀≤W → h≤η →
      ∀ {ε : ℝ}, 0<ε → ε≤ε₀ →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ u : F[k]→ℂ, ‖u‖≤V →
      ∀ AFrame : Set X[k,l],
      let q := ‖a‖^2
      let z (i : F[k]) := crossoverMicroscopicTestPoint (l+1) W a (u i)
      let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
      let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
      let U := (ginibreFlatCompactNormalization (l+1) (k+1) n).re
      let Δ := ginibreTangentFourierDeterminant l q
      let μ := ((ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict
        (ginibreFrameClippingBox (k:=k) (n:=l) ε)).restrict AFrame
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube (k:=k) (l:=l) d)
      let H := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
      let μν := μ.prod ν
      let Ω := (X[k,l]×(J[l]→M[k]))×U[k,l]
      P≠⊤ ∧ 0<G ∧ 0<U ∧ ∃ c : U[k,l]→ℝ, Measurable c ∧ (∀ Y,c Y∈Icc (0:ℝ) 1) ∧
      (∀ Y ∉ ginibreAngularFieldFailure θ,c Y=1) ∧
      (∀ Y ∈ ginibreAngularFieldFailure Θ,c Y=0) ∧
      let f (x : Ω) :=
        (c x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*
          Complex.exp (ginibreCenteredMicroscopicTrace a u W x.2)*
          ginibreCanonicalShiftedSchurIntegral a z W x.1.1 x.1.2 x.2
      Integrable f (μν.prod H) ∧
      ‖(((P.toReal/G)*(1/U)*Δ^((k+1)*(k+1)):ℝ):ℂ)*(∫ x,f x ∂μν.prod H)-
        ((μν.real univ:ℝ):ℂ)*ginibreOrbitalDiagonalIntegral u‖≤C*Real.sqrt h := by
  obtain ⟨d,ε₀,η,θ,C,W₀,hd,hε₀,hη,hθ,hC,Hcore⟩ :=
    exists_ginibreRetainedDenseNormalizedOrbitalEstimate hδ hδ' hV k hΘ
  refine ⟨d,ε₀,η,θ,C,W₀,hd,hε₀,hη,hθ,hC,?_⟩
  intro l n hL W h hW hh ε hε hε' a ha u hu AFrame q z P G U Δ μ ν H μν Ω
  obtain ⟨hP,hG,hU,χ,hχ,hχI,hCut,hInt,hErr⟩ :=
    Hcore (n:=n) hL hW hh hε hε' a ha u hu AFrame
  let c (Y : U[k,l]) := χ (Y 0,ginibreCyclicHeightIncrements Y)
  obtain ⟨hc,hIncl,hGood,hBad,_⟩ := ginibreRetainedCutoff_haar_pullback χ hχ hχI hCut
  refine ⟨hP,hG,hU,c,hc,hIncl,hGood,hBad,?_⟩
  dsimp only
  let f (p : Ω) := ginibreRingOrdinaryAngularFactor W n q p.2*
    Complex.exp (ginibreCenteredMicroscopicTrace a u W p.2)*
    ginibreCanonicalShiftedSchurIntegral a z W p.1.1 p.1.2 p.2
  have hCanon : Measurable (fun p : Ω ↦ ginibreCanonicalShiftedSchurIntegral a z W p.1.1 p.1.2 p.2) :=
    (measurable_ginibreCanonicalShiftedSchurIntegral a z W).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hf : Measurable f :=
    (((measurable_ginibreRingOrdinaryAngularFactor W n q).comp measurable_snd).mul
      (Complex.measurable_exp.comp ((measurable_ginibreCenteredMicroscopicTrace a u W).comp measurable_snd))).mul
      hCanon
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hMass : μν univ≤1 :=
    (Measure.prod_mono (Measure.restrict_le_self (s:=AFrame)) (le_rfl (a:=ν)) univ).trans
      (ginibreRetainedReferenceMeasure_univ_le_one k l W q d ε)
  let _ : IsFiniteMeasure μν := ⟨hMass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨hI,hE⟩ := integrable_and_integral_ginibreRetainedCutoff_haar μν χ hχ hf
    (by simpa only [f,mul_assoc] using hInt)
  refine ⟨by simpa only [f,mul_assoc] using hI,?_⟩
  have hErr' : ‖(((P.toReal/G)*(1/U)*Δ^((k+1)*(k+1)):ℝ):ℂ)*
      (∫ p : G[k]×((X[k,l]×(J[l]→M[k]))×U[k,l]),
        (χ (p.1,p.2.2):ℂ)*f (p.2.1,ginibreClosedHeightReadout p.1 p.2.2)
        ∂(complexUnitaryHaar F[k]).prod (μν.prod ((Measure.pi (fun _ : Fin l ↦
          complexUnitaryHaar F[k])).map ginibreClosedIncrements)))-
        ((μν.real univ:ℝ):ℂ)*ginibreOrbitalDiagonalIntegral u‖≤C*Real.sqrt h := by
    simpa only [f,mul_assoc] using hErr
  rw [hE] at hErr'
  simpa only [f,mul_assoc,c] using hErr'

end NHBandPoisson
