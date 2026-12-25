module

public import NHBandPoisson.GinibrePhysicalSchurGradeIntegral
public import NHBandPoisson.GinibreRetainedResidualEnvelope

/-! The positive-grade part of the physical conditional Schur
determinant has vanishing retained-chart integral as the band
aspect L/W tends to zero. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R[" k "," l "]" => (Fin (l+1) → M[k])
local notation "U[" k "," l "]" => (Fin (l+1) → G[k])

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) (F[k]) ℂ
local notation "C[" k "," l "]" => Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ
local notation "T[" k "]" => FlagLowerEntry (k+1)

set_option maxHeartbeats 12500000 in
theorem exists_lintegral_ginibreRetainedPositiveGrades_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {R₁ : ℝ} (hR₁ : 0≤R₁) :
    ∃ d : ℝ, 0<d ∧ ∀ {Aτ D B R₀ : ℝ}, 0<Aτ → 0<D → 0≤B → 0≤R₀ →
    ∃ (ε₀ η : ℝ) (W₀ : ℕ) (C₀ : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C₀≠⊤ ∧
    ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε τ : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → 0<τ → (l+1:ℝ)/W≤η →
      (l+1:ℝ)*τ≤Aτ*((l+1:ℝ)/W) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k] → ℂ, (∀ i, ‖z i‖≤1) →
      ∀ {ρ : ℝ}, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      (l+1:ℝ)*ρ≤R₀*Real.sqrt ((l+1:ℝ)/W) →
      ∀ {b : ℝ}, 0<b → ∀ v : U[k,l] → ℝ, Measurable v →
      ∀ ξ : U[k,l] → R[k,l], Measurable ξ → ∀ hξ : ∀ y i, (ξ y i).IsHermitian,
      (∀ y i, ginibreMatrixOperatorNorm (ξ y i)≤d) →
      (∀ y, (∑ i, (ginibreMatrixOperatorNorm (ξ y i))^2)≤D*ginibreTotalStepEnergy y) →
      let γ (y : U[k,l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hξ y i)
      let ω := ginibreSpectralHeatBridge (k+1) τ l
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
      (∫⁻ y, (w y)^2 ∂ω)≤ENNReal.ofReal B →
      (∀ᵐ y ∂ω.restrict {y | ∀ i, ginibreAngularStepEnergy (y i)<b}, ginibreOrderedFinProduct (γ y)=1) →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      let m := μ.prod (ν.prod (ω.withDensity w))
      ∀ a₀ : X[k,l]×R[k,l]×U[k,l] → G[k],
      let Y (x : X[k,l]×R[k,l]×U[k,l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      let Ω := X[k,l]×R[k,l]×U[k,l]
      ∀ (Q : Ω → V[k,l]) (U : Ω → C[k,l]) (Z : M[k]) (σ : ℝ),
      σ^2=((l+1:ℝ)*W)⁻¹ → ginibreHilbertSchmidtSq Z≤R₁ →
      Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      (∀ᵐ x ∂m, (U x)ᴴ*(U x)=1 ∧ (U x)*(U x)ᴴ+(Q x)*(Q x)ᴴ=1 ∧
        (∀ i, IsUnit (ginibreRingBlockRows (Q x) i).det) ∧
        let V : V[k,l] := ginibreRingFrameNormalScale l •
          ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x.1)
        ∀ i, (ginibreRingBlockRows (Q x) i)ᴴ*ginibreRingBlockRows (Q x) i=
          (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i) →
      let R (x : Ω) (i : J[l]) := x.2.1 i-ginibreRingRadialShift z (Y x) i
      let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
      let T (t : T[k] → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
      let N := (l+1:ℝ)*W
      (∫⁻ x : Ω, (ENNReal.ofReal (N/Real.pi))^(Fintype.card T[k])*
        (∫⁻ t : T[k] → ℂ, ENNReal.ofReal
          (Real.exp (-(W*ginibreRingPhysicalSchurCost x.1 (T t)+W*ginibreRingPhysicalSchurMixedError a x.1 (T t)))*
            ‖ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) (Q x) (U x) (R x) (Y x)/Δ-
              ginibreRingClosedScalarNormalized a z x.1 x.2.1 (Y x)‖)) ∂m)≤
        ENNReal.ofReal (Real.sqrt ((l+1:ℝ)/W))*C₀ := by
  obtain ⟨τ₀,d₁,hτ₀,hd₁,Hmoment⟩ := exists_lintegral_ginibreRetainedResidualEnvelope_moment hδ hδ' k 1
  obtain ⟨d₂,c,C,E,hd₂,hc,hC,hE,Hgrade⟩ :=
    exists_lintegral_ginibrePhysicalPositiveGrades_le k hδ hδ' (by norm_num : 0≤(1:ℝ)) hτ₀.le hR₁
  let K := ginibreRingScalarAngularConstant (k+1)
  have hK : 0≤K := ginibreRingScalarAngularConstant_nonneg _
  let d := min d₁ (min (1/160) (d₂/(9+K)))
  have hd : 0<d := lt_min hd₁ (lt_min (by norm_num) (div_pos hd₂ (by positivity)))
  have hdd₁ : d≤d₁ := min_le_left _ _
  have hSize : d≤1/160 := (min_le_right _ _).trans (min_le_left _ _)
  have hDd : (9+K)*d≤d₂ := by
    have h := (min_le_right d₁ _).trans (min_le_right (1/160) (d₂/(9+K)))
    exact (le_div_iff₀ (by positivity : 0<9+K)).mp h |>.trans_eq' (mul_comm _ _)
  have hd₂' : d≤d₂ := by nlinarith only [hDd,hd.le,mul_nonneg hK hd.le]
  refine ⟨d,hd,?_⟩
  intro Aτ D B R₀ hAτ hD hB hR₀
  obtain ⟨W₀,ε₁,η₁,J₀,hε₁,hη₁,hJ₀,Henv⟩ := Hmoment hC hE.le hAτ hD hB hR₀
  let r := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hr : 0≤r := Real.sqrt_nonneg _
  let ε₀ := min (min ε₁ 1) (d/(1+r))
  let η := min η₁ (c^2)
  let C₀ := ENNReal.ofReal ((2/c)*Real.exp (C+1/4))*J₀
  refine ⟨ε₀,η,W₀,C₀,lt_min (lt_min hε₁ zero_lt_one) (div_pos hd (by positivity)),
    lt_min hη₁ (sq_pos_of_pos hc),ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ₀,?_⟩
  intro l W hL hW₀ hW q ε τ hq hBulk hε hCut hτ ht hτr a ha z hz ρ hρ hρd hOff hρr b hb v hv
    ξ hmξ hξ hAngle hAngular γ ω w hw hClosed μ ν m a₀ Y Ω Q U Z σ hσ hZ hDiag hAlign R Δ T N
  have hCut₁ : ε≤ε₁ := hCut.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCutOne : ε≤1 := hCut.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hFrame : r*ε≤d := by
    have h := (le_div_iff₀ (by positivity : 0<1+r)).mp (hCut.trans (min_le_right _ _))
    nlinarith only [h,hε.le]
  let ν₁ := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
    (ginibreScalarWishartTube d₁)
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) hτ l
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  have hω : ω Set.univ≤1 := by simp
  have hwM : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff b).measurable hv
  have hMass : (ω.withDensity w) Set.univ≤(ENNReal.ofReal B)^(1/2:ℝ) :=
    (ginibreScalarAngularAbsoluteMass_le ω hω w hwM).trans (ENNReal.rpow_le_rpow hw (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))⟩
  have hTube : ginibreScalarWishartTube (k:=k) (l:=l) d⊆ginibreScalarWishartTube d₁ :=
    fun x hx i ↦ (hx i).trans hdd₁
  have hμ₁ : m≤μ.prod (ν₁.prod (ω.withDensity w)) := by
    exact Measure.prod_mono le_rfl (Measure.prod_mono (Measure.restrict_mono hTube le_rfl) le_rfl)
  let E₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
  let E₁ (x : Ω) := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x.1) (ginibrePhysicalFrameForward x.1)
    (R x) (Y x) a
  let f (x : Ω) := ENNReal.ofReal
    (ginibrePhysicalSchurFrameEnvelope x.1*‖(E₁ x).det/E₀.det‖*
      Real.exp (C*(ginibreFrameTangentGreedyIntervalCount τ₀ x.1:ℝ)^2+
        E*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x.1)))
  have hf : (∫⁻ x, f x ∂m)≤J₀ := by
    refine (lintegral_mono' hμ₁ le_rfl).trans ?_
    simpa only [f,pow_one] using Henv hL hW₀ hW hq hBulk hε hCut₁ hτ (ht.trans (min_le_left _ _))
      hτr a ha z hz hρ (hρd.trans hdd₁) hOff hρr hb v hv ξ hmξ hξ
      (fun y i ↦ (hAngle y i).trans hdd₁) hAngular hw hClosed a₀
  have hChart := ae_ginibreScalarReference_chart (W:=W) (ginibreFrameNormalizedTrueTangentMeasure k l W q) ω
    hε.le hb hFrame v ξ hξ hAngle hClosed a₀
  have hClip : ∀ᵐ x : Ω ∂m, x.1∈ginibreFrameClippingBox ε :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_ginibreFrameClippingBox _))
  let α := ENNReal.ofReal
    (Real.sqrt ((l+1:ℝ)/W)*((2/c)*Real.exp (C+1/4)))
  calc
    _ ≤ ∫⁻ x, α*f x ∂m := by
      apply lintegral_mono_ae
      filter_upwards [hChart,hAlign,hClip] with x hx hAx hCx
      obtain ⟨_,hY,hS,_⟩ := hx
      have hSmall (i : J[l]) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x.1 i)≤1/160 :=
        (hS i).1.trans hSize
      have hField (i : J[l]) :
          ‖ginibrePhysicalFrameBackward x.1 i-1‖≤d₂ ∧
          ‖ginibrePhysicalFrameForward x.1 i-1‖≤d₂ ∧ ‖x.2.1 i-1‖≤d₂ := by
        obtain ⟨hg,hh⟩ := ginibreRingClosedFrame_local_size x.1 (fun j ↦ (hSmall j).trans (by norm_num)) i
        exact ⟨hg.trans (by have hs := (hS ((finRotate (l+1)).symm i)).1
                            nlinarith only [hs,hDd,hd.le,mul_nonneg hK hd.le]),
          hh.trans (by have hs := (hS i).1
                       nlinarith only [hs,hDd,hd.le,mul_nonneg hK hd.le]),
          (hS i).2.1.trans hd₂'⟩
      have hY₂ (i : J[l]) : ‖((Y x i)⁻¹*Y x (finRotate (l+1) i)).val-1‖≤d₂ := by
        have h := norm_ginibreRingAngularAdjacent_sub_one_le (Nat.succ_pos k) (Y x) (ξ x.2.2)
          (hξ x.2.2) hY i ((hS i).2.2.trans (hSize.trans (by norm_num)))
        exact h.trans ((mul_le_mul_of_nonneg_left (hS i).2.2 hK).trans (by
          nlinarith only [hDd,hd.le]))
      have h := Hgrade hL x.1 (fun i j ↦ (hCx i j).trans hCutOne) hSmall
        (ginibrePhysicalSchurHeight_pos x.1) (norm_ginibreFramePhysicalPrefix_le_polynomial x.1)
        a ha z (fun i ↦ ⟨hz i,(hOff i).trans (hρd.trans hd₂')⟩) x.2.1 (Y x) hField hY₂
        Z σ W (by exact_mod_cast hW) (ht.trans (min_le_right _ _)) hσ hZ hDiag
        (Q x) (U x) hAx.1 hAx.2.1 hAx.2.2.1 hAx.2.2.2
      refine h.trans_eq ?_
      unfold α f ginibrePhysicalSchurFrameEnvelope
      rw [← ENNReal.ofReal_mul (by positivity : 0≤Real.sqrt ((l+1:ℝ)/W)*((2/c)*Real.exp (C+1/4))),
        ← ENNReal.ofReal_mul (by positivity : 0≤2*Real.sqrt ((l+1:ℝ)/W)/c)]
      congr 1
      let j := (ginibreFrameTangentGreedyIntervalCount τ₀ x.1:ℝ)
      let X₄ := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x.1)
      have hExp : Real.exp (C*(1+j^2)+1/4+E*W*X₄)=
          Real.exp (C+1/4)*Real.exp (C*j^2+E*W*X₄) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change 2*Real.sqrt ((l+1:ℝ)/W)/c*
          (‖(ginibreFramePhysicalJacobian x.1)^(k+1)‖*‖(E₁ x).det/E₀.det‖*
            Real.exp (C*(1+j^2)+1/4+E*W*X₄)*(2*(ginibrePhysicalSchurHeight x.1)^2)^(Fintype.card T[k]))=_
      rw [hExp]
      change _=Real.sqrt ((l+1:ℝ)/W)*((2/c)*Real.exp (C+1/4))*
        (‖(ginibreFramePhysicalJacobian x.1)^(k+1)‖*(2*(ginibrePhysicalSchurHeight x.1)^2)^(Fintype.card T[k])*
           ‖(E₁ x).det/E₀.det‖*Real.exp (C*j^2+E*W*X₄))
      ring
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl hf).trans_eq ?_
      unfold C₀
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc]

end NHBandPoisson
