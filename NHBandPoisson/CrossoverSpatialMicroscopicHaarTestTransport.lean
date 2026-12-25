module

public import NHBandPoisson.CrossoverSpatialMicroscopicHaarResponse

/-! Integration of the microscopic Haar response in the strict triangular and frame coordinates. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1) → ℂ
local notation "G[" k "," l "]" => (J[l] → M[k]) × P[k]

set_option maxHeartbeats 13000000 in
theorem lintegral_crossoverSpatialMicroscopicHaarResponse (k l m p : ℕ) (hp : 0 < p)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3 ≤ l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ 0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤)
    (ξ : F[k] → ℂ) (a : J[l] → ℂ) (f : G[k,l] → ℝ≥0∞) (hf : Measurable f)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    let W := (k+1)+p
    let c := crossoverSpatialMicroscopicScale l W
    let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
    let σ := (6*(W:ℝ≥0))⁻¹
    let G (u : ComplexUnitary R[k,m]) (i : J[l]) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    let μ := (complexUnitaryHaar R[k,m]).prod (crossoverSpatialStrictMeasure k)
    let g (x : (GinibreHermitianComponent (k+1) → RingIncrements (l+1)) × P[k]) :=
      f (crossoverSpatialFrameGram k l x.1,x.2)
    (∫⁻ v, crossoverSpatialFiniteHaarResponse d q σ (fun i ↦ c*a i) v.1 (fun i ↦ c*ξ i) (c • v.2) *
      f (G v.1,v.2) ∂μ) =
      (crossoverSpatialPolarResponseRatio k l W)⁻¹ * crossoverSpatialCenteredHaarPinNormalization k l p *
        crossoverSpatialDividedResponseTest k l W ξ a g := by
  intro W c q σ G μ g
  let μ₀ := complexUnitaryHaar R[k,m]
  let μ₁ := crossoverSpatialStrictMeasure k
  let D (v : Matrix R[k,m] F[k] ℂ × (J[l] → M[k])) :=
    schurFlagRingSpatialConstraintDensity d q σ v.1 v.2
  let readD (u : ComplexUnitary R[k,m]) : Matrix R[k,m] F[k] ℂ × (J[l] → M[k]) :=
    (schurFlagUnitaryColumns u,0)
  let D₀ := D ∘ readD
  let raw (v : ComplexUnitary R[k,m] × P[k]) :=
    crossoverSpatialFiniteHaarResponse d q σ (fun i ↦ c*a i) v.1 (fun i ↦ c*ξ i) (c • v.2)
  let f₀ (v : ComplexUnitary R[k,m] × P[k]) := raw v * f (G v.1,v.2)
  let R₀ := crossoverSpatialPolarResponseRatio k l W
  let H₀ := crossoverSpatialCenteredHaarPinNormalization k l p
  let A := crossoverSpatialDividedResponseTest k l W ξ a g
  let eval := crossoverSpatialGramDividedResponse k l W ξ a
  let F₀ (v : G[k,l]) := f v * eval v
  have hEval : Measurable eval := measurable_crossoverSpatialGramDividedResponse k l W ξ a
  have hF₀ : Measurable F₀ := hf.mul hEval
  have hQ : Measurable (schurFlagUnitaryColumns (k:=k+1) (m:=m)) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hD : Measurable D := measurable_schurFlagRingSpatialConstraintDensity_joint d q σ
  have hReadD : Measurable readD := hQ.prodMk measurable_const
  have hD₀ : Measurable D₀ := hD.comp hReadD
  have hW : 0 < W := by unfold W; omega
  have hWp : k+1 < W := by unfold W; omega
  have hG : Measurable G := (measurable_schurFlagRingBlockMass_field d).comp hQ
  let read (v : ComplexUnitary R[k,m] × P[k]) : G[k,l] := (G v.1,v.2)
  have hr : Measurable read := hG.prodMap measurable_id
  have hTest : Measurable (fun v : ComplexUnitary R[k,m] × P[k] ↦ F₀ (G v.1,v.2)) := by
    change Measurable (F₀ ∘ read)
    exact hF₀.comp hr
  let good (v : ComplexUnitary R[k,m] × P[k]) := Integrable
    (fun R ↦ crossoverSpatialGramCoordinateWeight k l W ξ a ((G v.1,v.2),R))
    (crossoverSpatialFullRadialAngularMeasure k l W)
  have hInt₀ : ∀ᵐ v ∂(μ₀.withDensity D₀).prod μ₁, good v :=
    ae_integrable_crossoverSpatialGramCoordinateWeight_haar k l m p d hL hMass₀ hMassF ξ a hInt
  have hDensity : (μ₀.withDensity D₀).prod μ₁ =
      μ.withDensity (fun v : ComplexUnitary R[k,m] × P[k] ↦ D₀ v.1) :=
    prod_withDensity_left hD₀
  have hDM : Measurable (fun v : ComplexUnitary R[k,m] × P[k] ↦ D₀ v.1) :=
    hD₀.comp measurable_fst
  have hInt' : ∀ᵐ v ∂μ, D₀ v.1 ≠ 0 → good v := by
    have hIntD : ∀ᵐ v ∂μ.withDensity (fun v : ComplexUnitary R[k,m] × P[k] ↦ D₀ v.1), good v :=
      hDensity ▸ hInt₀
    exact (ae_withDensity_iff hDM).mp hIntD
  let pivot := schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q
  have hMassU : ∀ᵐ u ∂μ₀, ∀ i, (G u i).PosDef :=
    ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) p)
  have hPivotU : ∀ᵐ u ∂μ₀, ∀ j,
      (schurFlagRowPivotBlock pivot (schurFlagUnitaryColumns u) j).det ≠ 0 :=
    ae_haarFlag_rowPivots_ne_zero pivot
  have hProj : QuasiMeasurePreserving (Prod.fst : ComplexUnitary R[k,m] × P[k] → ComplexUnitary R[k,m])
      μ μ₀ := Measure.quasiMeasurePreserving_fst
  have hMass := hProj.ae hMassU
  have hPivot := hProj.ae hPivotU
  have hEq : ∀ᵐ v ∂μ, R₀*f₀ v = D₀ v.1*F₀ (G v.1,v.2) := by
    filter_upwards [hMass,hPivot,hInt'] with v hv hpv hi
    have h : R₀*raw v = D₀ v.1*eval (G v.1,v.2) :=
      crossoverSpatialMicroscopicHaarResponse_mul_ratio k l m p hp d v.1 ξ v.2 a hv hpv hi
    unfold f₀ F₀
    rw [← mul_assoc,h]
    ac_rfl
  obtain ⟨hR₀,hRF⟩ := crossoverSpatialPolarResponseRatio_ne_zero_ne_top k l W hWp
  have hScale (v : ComplexUnitary R[k,m] × P[k]) :
      R₀⁻¹*(R₀*f₀ v) = f₀ v := by rw [← mul_assoc,ENNReal.inv_mul_cancel hR₀ hRF,one_mul]
  have hTransport := lintegral_crossoverSpatialCenteredHaarStrict_eq k l m p d hL hMass₀ hMassF F₀ hF₀
  have hTrans : (∫⁻ v, F₀ (G v.1,v.2) ∂(μ₀.withDensity D₀).prod μ₁) = H₀ * A := by
    refine hTransport.trans ?_
    congr 1
    unfold A crossoverSpatialDividedResponseTest
    apply lintegral_congr
    intro v
    unfold F₀ g eval
    rw [crossoverSpatialGramDividedResponse_eq]
  rw [hDensity,lintegral_withDensity_eq_lintegral_mul _ hDM hTest] at hTrans
  change (∫⁻ v, D₀ v.1*F₀ (G v.1,v.2) ∂μ) = H₀*A at hTrans
  change (∫⁻ v, f₀ v ∂μ) = R₀⁻¹*H₀*A
  calc
    _ = ∫⁻ v, R₀⁻¹*(D₀ v.1*F₀ (G v.1,v.2)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hEq] with v hv
      rw [← hv,hScale]
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR₀), hTrans, mul_assoc]

end NHBandPoisson
