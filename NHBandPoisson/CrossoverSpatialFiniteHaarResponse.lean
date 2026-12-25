module

public import NHBandPoisson.CrossoverSpatialFinitePinCoordinates

/-! A measurable finite Schur response from the Gaussian regression
formula, with its equivalent canonical polar determinant expression. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {r L W m : ℕ}
local notation "F" => Fin r
local notation "J" => Fin L
local notation "R" => F ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "V" => Matrix R F ℂ
local notation "A" => Matrix F F ℂ
local notation "Z" => F → ℂ
local notation "P" => FlagLowerEntry r → ℂ

theorem measurable_schurFlagRingSpatialConstraintDensity_joint
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k:=r) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) :
    Measurable (fun p : V × (J → A) ↦ schurFlagRingSpatialConstraintDensity d q σ p.1 p.2) := by
  unfold schurFlagRingSpatialConstraintDensity
  apply Finset.measurable_fun_prod
  intro j _
  have hQ : Measurable (Prod.fst : V × (J → A) → V) := measurable_fst
  have ha : Measurable (fun p : V × (J → A) ↦ p.2 (d j).1) :=
    (measurable_pi_apply (d j).1).comp measurable_snd
  have hp : Measurable (fun p : V × (J → A) ↦ p.1 * p.2 (d j).1) :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp (hQ.prodMk ha)
  exact measurable_gaussianConstraintRowDensity_family σ
    ((measurable_schurFlagSplitConstraint (schurFlagReindexedRingSupport d) q j).comp hQ)
    (hp.eval (a:=j))

theorem measurable_schurFlagSpatialRegressionMatrix_joint
    (S : R → R → Prop) [DecidableRel S] (q : SchurFlagSupportedPivots (k:=r) S) :
    Measurable (fun p : (V × V) × SchurFlagSplitRows S q ↦
      schurFlagSpatialRegressionMatrix S q p.1.1 p.1.2 p.2) := by
  let Y := SchurFlagSplitRows S q
  let Ω := (V × V) × Y
  have hRows : Measurable (fun p : Ω ↦ schurFlagSpatialRegressionRows S q p.1.1 p.1.2 p.2) := by
    apply Measurable.of_eval
    intro j
    let C (p : Ω) := schurFlagSplitConstraint S q p.1.1 j
    have hC : Measurable C := (measurable_schurFlagSplitConstraint S q j).comp
      (measurable_fst.comp measurable_fst)
    have hx : Measurable (fun p : Ω ↦ p.2 j) := (measurable_pi_apply j).comp measurable_snd
    have ht : Measurable (fun p : Ω ↦ p.1.2 j) := (measurable_snd.comp measurable_fst).eval (a:=j)
    have hCx : Measurable (fun p : Ω ↦ C p *ᵥ p.2 j) :=
      (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (hC.prodMk hx)
    exact (hx.sub (measurable_gaussianConstraintLift_family hC hCx)).add
      (measurable_gaussianConstraintLift_family hC ht)
  exact (measurable_schurFlagSplitRowsMatrix S q).comp hRows

theorem measurable_schurFlagRingSpatialRowTargets_joint (d : R ≃ Site W L) :
    Measurable (fun p : V × (J → A) ↦ schurFlagRingSpatialRowTargets d p.1 p.2) := by
  apply Measurable.of_eval_matrix
  intro j t
  let f (p : V × (J → A)) := p.1 * p.2 (d j).1
  have hA : Measurable (fun p : V × (J → A) ↦ p.2 (d j).1) :=
    (measurable_pi_apply (d j).1).comp measurable_snd
  have hf : Measurable f := (continuous_fst.matrix_mul continuous_snd).measurable.comp
    (measurable_fst.prodMk hA)
  change Measurable (fun p : V × (J → A) ↦ f p j t)
  exact hf.eval_matrix

def crossoverSpatialFiniteHaarResponse (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k:=r) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) (δ : J → ℂ) (u : U) (z : Z) (v : P) : ℝ≥0∞ :=
  let S := schurFlagReindexedRingSupport d
  let Q := schurFlagUnitaryColumns u
  let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
  let c := schurFlagRingSpatialRowTargets d Q a
  let Δ := Matrix.diagonal (fun j : R ↦ δ (d j).1)
  schurFlagRingSpatialConstraintDensity d q σ Q a *
    ∫⁻ x, schurFlagUnitaryComplementDetWeight u z (schurFlagSpatialRegressionMatrix S q Q c x+Δ)
      ∂schurFlagRegressionSampleLaw S q σ

set_option maxHeartbeats 8000000 in
theorem measurable_crossoverSpatialFiniteHaarResponse (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k:=r) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) (δ : J → ℂ) :
    Measurable (fun p : U × (Z × P) ↦ crossoverSpatialFiniteHaarResponse d q σ δ p.1 p.2.1 p.2.2) := by
  let T := U × (Z × P)
  let S := schurFlagReindexedRingSupport d
  let Y := SchurFlagSplitRows S q
  let Q (p : T) : V := schurFlagUnitaryColumns p.1
  let a (p : T) : J → A := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral p.2.1 p.2.2) δ
  let c (p : T) : V := schurFlagRingSpatialRowTargets d (Q p) (a p)
  let Δ := Matrix.diagonal (fun j : R ↦ δ (d j).1)
  have hQ : Measurable Q := (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable.comp measurable_fst
  have hA : Measurable (fun p : T ↦ schurFlagUpperOfSpectral p.2.1 p.2.2) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp measurable_snd
  have ha : Measurable a := by
    apply Measurable.of_eval
    intro j
    exact hA.sub_const (δ j • (1:A))
  let params (p : T) : V × (J → A) := (Q p,a p)
  have hParams : Measurable params := hQ.prodMk ha
  have hc : Measurable c := (measurable_schurFlagRingSpatialRowTargets_joint d).comp hParams
  let f₀ (p : V × (J → A)) := schurFlagRingSpatialConstraintDensity d q σ p.1 p.2
  let f := f₀ ∘ params
  have hf₀ : Measurable f₀ := measurable_schurFlagRingSpatialConstraintDensity_joint d q σ
  have hf : Measurable f := hf₀.comp hParams
  let read (p : T × Y) : (V × V) × Y := ((Q p.1,c p.1),p.2)
  have hRead : Measurable read := ((hQ.prodMk hc).comp measurable_fst).prodMk measurable_snd
  let X₀ (p : T × Y) := schurFlagSpatialRegressionMatrix S q (Q p.1) (c p.1) p.2 + Δ
  have hX₀ : Measurable X₀ := ((measurable_schurFlagSpatialRegressionMatrix_joint S q).comp hRead).add_const Δ
  let inp (p : T × Y) : (U × Z) × Matrix R R ℂ := ((p.1.1,p.1.2.1),X₀ p)
  have hU : Measurable (fun p : T × Y ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hZ : Measurable (fun p : T × Y ↦ p.1.2.1) :=
    (measurable_fst.comp measurable_snd).comp measurable_fst
  have hInp : Measurable inp := (hU.prodMk hZ).prodMk hX₀
  let w (p : (U × Z) × Matrix R R ℂ) := schurFlagUnitaryComplementDetWeight p.1.1 p.1.2 p.2
  let g := w ∘ inp
  have hw : Measurable w := measurable_schurFlagUnitaryComplementDetWeight
  have hg : Measurable g := hw.comp hInp
  let ν := schurFlagRegressionSampleLaw S q σ
  have : IsProbabilityMeasure ν := by
    unfold ν schurFlagRegressionSampleLaw
    infer_instance
  let h (p : T) := ∫⁻ x, g (p,x) ∂ν
  have hh : Measurable h := hg.lintegral_prod_right'
  change Measurable (fun p ↦ f p * h p)
  exact hf.mul hh

set_option maxHeartbeats 6500000 in
theorem crossoverSpatialFiniteHaarResponse_eq_polar {l p : ℕ} (d : R ≃ Site (r+p) (l+1))
    (q : SchurFlagSupportedPivots (k:=r) (schurFlagReindexedRingSupport d))
    (hW : 0 < r+p) (δ : Fin (l+1) → ℂ) (u : U) (z : Z) (v : P)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ j, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) j).det ≠ 0) :
    let w := ((r+p:ℕ):ℝ≥0)
    let σ := (6*w)⁻¹
    let Q := ginibreRingCanonicalAmplitude d u
    let V₀ := ginibreRingCanonicalComplement d u
    let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
    let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
      Q V₀ V₀ a (Matrix.diagonal (fun i : Fin (l+1) × F ↦ -δ i.1))
    let C (i : Fin (l+1)) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q V₀
    let E (i : Fin (l+1)) := V₀ᴴ * ginibreRingAmplitudeBlock i * V₀
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w r r)
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar F)
    crossoverSpatialFiniteHaarResponse d q σ δ u z v =
      schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) a *
        ENNReal.ofReal (∫ X : Fin (l+1) → A, ∫ Y : Fin (l+1) → ComplexUnitary F,
          ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) H z (fun i j ↦ z j - δ i)
            E C ginibreRingOrdinaryWeight p (fun i ↦ X i * (Y i).val) (fun i ↦ (Y i).valᴴ) ∂μ ∂ν).re := by
  intro w σ Q V₀ a H C E ν μ
  unfold crossoverSpatialFiniteHaarResponse
  apply congrArg (schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) a * ·)
  exact (lintegral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt d q hW u a δ z hPivot).trans
    (congrArg (fun x : ℂ ↦ ENNReal.ofReal x.re)
      (integral_schurFlagRingSpatialGinibreDualityMatrixAt_eq_canonicalPolar d u hW hMass a δ z))

end NHBandPoisson
