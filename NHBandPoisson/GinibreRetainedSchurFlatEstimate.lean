module

public import NHBandPoisson.GinibreRetainedSchurSourceComparison
public import NHBandPoisson.GinibreScalarReferenceError
public import NHBandPoisson.GinibreClosedScalarMeasurable

/-! Quantitative retained-reference comparison for the full
source-dependent special determinant of Theorem 1.5. -/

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

set_option maxHeartbeats 12000000 in
theorem exists_lintegral_ginibreRetainedSchurFlatEstimate {δ : ℝ}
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
      ∀ (Q : Ω → V[k,l]) (Qperp : Ω → P[k,l]) (Z : M[k]) (σ : ℝ),
      σ^2=((l+1:ℝ)*W)⁻¹ → ginibreHilbertSchmidtSq Z≤R₁ →
      Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      (∀ x : Ω, (Qperp x)ᴴ*(Qperp x)=1 ∧ (Qperp x)*(Qperp x)ᴴ+(Q x)*(Q x)ᴴ=1 ∧
        (∀ i, IsUnit (ginibreRingBlockRows (Q x) i).det) ∧
        let V : V[k,l] := ginibreRingFrameNormalScale l •
          ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x.1)
        ∀ i, (ginibreRingBlockRows (Q x) i)ᴴ*ginibreRingBlockRows (Q x) i=
          (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i) →
      let R (x : Ω) (i : J[l]) := x.2.1 i-ginibreRingRadialShift z (Y x) i
      let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
      let T (t : T[k] → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
      let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card T[k])
      (∫⁻ x : Ω, ENNReal.ofReal ‖(c:ℂ)*(∫ t : T[k] → ℂ,
        (ginibreRingPhysicalSchurTriangularWeight x.1 a z W t:ℂ)*
          (ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) (Q x) (Qperp x) (R x) (Y x)/Δ))-
        (Real.exp (-z₀):ℂ)‖ ∂m)≤C*(ENNReal.ofReal h)^(1/2:ℝ) := by
  obtain ⟨d₁,hd₁,H₁₀⟩ := exists_lintegral_ginibreRetainedPositiveGrades_le hδ hδ' k hR₁
  obtain ⟨d₂,hd₂,H₂₀⟩ := exists_lintegral_ginibreScalarReference_normalized_error hδ hδ' k 0
  let d := min d₁ d₂
  refine ⟨d,lt_min hd₁ hd₂,?_⟩
  intro Aτ D B R₀ AHeight AWind R₂ hAτ hD hB hR₀ hAH hAW
  obtain ⟨ε₁,η₁,W₁,C₁,hε₁,hη₁,hC₁,H₁⟩ := H₁₀ hAτ hD hB hR₀
  obtain ⟨W₂,ε₂,η₂,C₂,hε₂,hη₂,hC₂,H₂⟩ := H₂₀ hAτ hD hB hAH hAW hR₀
  obtain ⟨W₃,ε₃,η₃,C₃,C₄,hε₃,hη₃,hC₃,hC₄,H₃⟩ :=
    exists_lintegral_ginibreRetainedSchurSource_flat_error_le (R₀:=R₂) (ζ:=0) hδ hδ' le_rfl k
  let B' := (ENNReal.ofReal B)^(1/2:ℝ)
  have hB' : B'≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let C := C₁+B'*C₃+(B'*C₄)^(1/2:ℝ)*C₂^(1/2:ℝ)
  have hC : C≠⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hC₁,ENNReal.mul_ne_top hB' hC₃⟩,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hB' hC₄))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₂)⟩
  refine ⟨min ε₁ (min ε₂ ε₃),min η₁ (min η₂ η₃),max W₁ (max W₂ W₃),C,
    lt_min hε₁ (lt_min hε₂ hε₃),lt_min hη₁ (lt_min hη₂ hη₃),hC,?_⟩
  intro l W hL hW₀ hW q ε τ hq hBulk hε hCut hτ hRatio hτR a ha z hz ρ hρ hρd hOff hρr z₀ hz₀ b hb v hv ξ hmξ
    hξ hAngle hEnergy γ hγ ω S w hw hClose h hHeight hWind μ ν m Ω a₀ ha₀ Y Q Qperp Z σ hσ hZ hDiag hAlign R Δ T c
  have hW₁ := (le_max_left _ _).trans hW₀
  have hW₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hW₀
  have hW₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hW₀
  have hε₁' := hCut.trans (min_le_left _ _)
  have hε₂' := hCut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃' := hCut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη₁' := hRatio.trans (min_le_left _ _)
  have hη₂' := hRatio.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₃' := hRatio.trans ((min_le_right _ _).trans (min_le_right _ _))
  let ν₀ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let ν₁ := ν₀.restrict (ginibreScalarWishartTube (k:=k) (l:=l) d₁)
  let ν₂ := ν₀.restrict (ginibreScalarWishartTube (k:=k) (l:=l) d₂)
  have hwm : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff b).measurable hv
  let _ : IsProbabilityMeasure ν₀ := by
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
      isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
    unfold ν₀
    infer_instance
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) hτ l
  have hωw : (ω.withDensity w) Set.univ≤B' :=
    (ginibreScalarAngularAbsoluteMass_le ω prob_le_one w hwm).trans (ENNReal.rpow_le_rpow hw (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hωw.trans_lt (lt_top_iff_ne_top.mpr hB')⟩
  have hTube₁ : ginibreScalarWishartTube (k:=k) (l:=l) d⊆ginibreScalarWishartTube d₁ :=
    fun ⦃_⦄ hx i ↦ (hx i).trans (min_le_left _ _)
  have hTube₂ : ginibreScalarWishartTube (k:=k) (l:=l) d⊆ginibreScalarWishartTube d₂ :=
    fun ⦃_⦄ hx i ↦ (hx i).trans (min_le_right _ _)
  have hν₁ : ν≤ν₁ := Measure.restrict_mono hTube₁ le_rfl
  have hν₂ : ν≤ν₂ := Measure.restrict_mono hTube₂ le_rfl
  have hμν (υ : Measure R[k,l]) [SFinite υ] (hυ : ν≤υ) : m≤μ.prod (υ.prod (ω.withDensity w)) :=
    Measure.prod_mono le_rfl (Measure.prod_mono hυ le_rfl)
  have hPos₀ := H₁ hL hW₁ hW hq hBulk hε hε₁' hτ hη₁' hτR a ha z hz hρ (hρd.trans (min_le_left _ _)) hOff hρr
    hb v hv ξ hmξ hξ (fun y i ↦ (hAngle y i).trans (min_le_left _ _)) hEnergy hw hClose
    a₀ Q Qperp Z σ hσ hZ hDiag (Filter.Eventually.of_forall hAlign)
  have hScalar₀ := H₂ hL hW₂ hW q hq hBulk ε hε hε₂' τ hτ hη₂' hτR a ha z hz ρ hρ
    (hρd.trans (min_le_right _ _)) hOff hρr b hb v hv ξ hmξ hξ (fun y i ↦ (hAngle y i).trans (min_le_right _ _))
    hEnergy hγ hw hClose (by exact hHeight) (by exact hWind) a₀
  let D' (x : Ω) := ginibreRingClosedScalarNormalized a z x.1 x.2.1 (Y x)
  let F' (x : Ω) (t : T[k] → ℂ) :=
    ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) (Q x) (Qperp x) (R x) (Y x)/Δ
  have hH₀ : 0≤h := by unfold h; positivity
  have hPos : (∫⁻ x : Ω, ENNReal.ofReal c*(∫⁻ t : T[k] → ℂ,
      ENNReal.ofReal (ginibreRingPhysicalSchurTriangularWeight x.1 a z W t*‖F' x t-D' x‖)) ∂m)≤
      C₁*(ENNReal.ofReal h)^(1/2:ℝ) := by
    refine (lintegral_mono' (hμν ν₁ hν₁) le_rfl).trans ?_
    unfold c
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_rpow_of_nonneg hH₀ (by norm_num),
      ← Real.sqrt_eq_rpow,mul_comm C₁]
    exact hPos₀
  have hScalar : (∫⁻ x : Ω, ENNReal.ofReal (‖D' x-1‖^2) ∂m)≤C₂*ENNReal.ofReal h := by
    refine (lintegral_mono' (hμν ν₂ hν₂) le_rfl).trans ?_
    simpa only [h,D',Nat.zero_add,Nat.mul_one,pow_one] using hScalar₀
  have hY : Measurable Y := (measurable_ginibreClosedHeightReadout l).comp
    (ha₀.prodMk (hγ.comp (measurable_snd.comp measurable_snd)))
  have hD' : Measurable D' := measurable_ginibreRingClosedScalarNormalized a z measurable_fst
    (measurable_fst.comp measurable_snd) hY
  have hν : ν Set.univ≤1 := by unfold ν; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have ha' : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a,sq_nonneg (‖a‖-1)]
  have hFull := H₃ hL hW₃ hW hq hBulk hε hε₃' hη₃' a z ha' hz₀ ν ω hν prob_le_one w hwm
    ENNReal.ofReal_ne_top hw Y Q Qperp hD' C₁ C₂ hPos hScalar
  refine hFull.trans_eq ?_
  simp only [C,B',h,ENNReal.ofReal_zero,mul_zero,zero_add,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1/2:ℝ)),add_mul]
  ac_rfl

end NHBandPoisson
