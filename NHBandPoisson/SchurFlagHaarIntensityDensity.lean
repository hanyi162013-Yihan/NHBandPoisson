module

public import NHBandPoisson.SchurFlagJointMeasurable

/-! A measurable density of the actual ordered band factorial intensity. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "U" => ComplexUnitary R
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

def schurFlagRegressionSampleLaw (σ : ℝ≥0) : Measure (SchurFlagSplitRows S q) :=
  Measure.pi (fun r : R ↦ Measure.pi (fun _ : Fin k ⊕ SchurFlagFreeLabel S q r ↦ circularGaussian σ))

def schurFlagHaarDetMoment (σ : ℝ≥0) (u : U) (z : Z) (v : P) : ℝ≥0∞ :=
  ∫⁻ x, schurFlagUnitaryComplementDetWeight u z (schurFlagSplitRowsMatrix S q
    (schurFlagIntrinsicRegressionMap S q (schurFlagUnitaryColumns u,schurFlagUpperOfSpectral z v) x))
    ∂schurFlagRegressionSampleLaw S q σ

theorem continuous_schurFlagUpperOfSpectral :
    Continuous (fun p : Z × P ↦ schurFlagUpperOfSpectral p.1 p.2) := by
  have h : Continuous (Matrix.diagonal : Z → Matrix (Fin k) (Fin k) ℂ) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using (continuous_apply i : Continuous (fun z : Z ↦ z i))
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  exact (h.comp continuous_fst).add
    ((schurFlagStrictUpperInsert k).toContinuousLinearMap.continuous.comp continuous_snd)

set_option maxHeartbeats 2400000 in
theorem measurable_schurFlagHaarDetMoment (σ : ℝ≥0) :
    Measurable (fun p : (U × Z) × P ↦ schurFlagHaarDetMoment S q σ p.1.1 p.1.2 p.2) := by
  let Ω := (U × Z) × P
  let w (p : Ω) := (schurFlagUnitaryColumns p.1.1,schurFlagUpperOfSpectral p.1.2 p.2)
  have hQ : Measurable (schurFlagUnitaryColumns (k := k) (m := m)) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have h₁ : Measurable (fun p : Ω ↦ schurFlagUnitaryColumns p.1.1) :=
    hQ.comp (measurable_fst.comp measurable_fst)
  have h₂ : Measurable (fun p : Ω ↦ schurFlagUpperOfSpectral p.1.2 p.2) :=
    (continuous_schurFlagUpperOfSpectral (k := k)).measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hw : Measurable w := h₁.prodMk h₂
  let Y := SchurFlagSplitRows S q
  let F (p : Ω × Y) := schurFlagIntrinsicRegressionMap S q (w p.1) p.2
  have hReg : Measurable F := (measurable_schurFlagIntrinsicRegressionMap S q).comp
    ((hw.comp measurable_fst).prodMk measurable_snd)
  let B (p : Ω × Y) : (U × Z) × Matrix R R ℂ :=
    (p.1.1,schurFlagSplitRowsMatrix S q (F p))
  have hB : Measurable B := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_schurFlagSplitRowsMatrix S q).comp hReg)
  let D (p : Ω × Y) := schurFlagUnitaryComplementDetWeight (B p).1.1 (B p).1.2 (B p).2
  have hMeas : Measurable D := measurable_schurFlagUnitaryComplementDetWeight.comp hB
  let ν := schurFlagRegressionSampleLaw S q σ
  let _ : SFinite ν := by
    unfold ν schurFlagRegressionSampleLaw
    infer_instance
  change Measurable (fun p : Ω ↦ ∫⁻ x, D (p,x) ∂ν)
  exact hMeas.lintegral_prod_right' (ν := ν)

set_option maxHeartbeats 2400000 in
theorem schurFlagHaarDetMoment_eq_regression (σ : ℝ≥0) (u : U) (z : Z) (v : P)
    (hU : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) r).det ≠ 0) :
    schurFlagHaarDetMoment S q σ u z v =
      ∫⁻ y, schurFlagUnitaryComplementDetWeight u z (schurFlagSplitRowsMatrix S q y)
        ∂schurFlagRowRegression S q (σ := σ) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v) := by
  let p := (schurFlagUnitaryColumns u,schurFlagUpperOfSpectral z v)
  let Y := SchurFlagSplitRows S q
  let M (y : Y) : (U × Z) × Matrix R R ℂ := ((u,z),schurFlagSplitRowsMatrix S q y)
  have hM : Measurable M := measurable_const.prodMk (measurable_schurFlagSplitRowsMatrix S q)
  let G (p : (U × Z) × Matrix R R ℂ) := schurFlagUnitaryComplementDetWeight p.1.1 p.1.2 p.2
  have hG : Measurable G := measurable_schurFlagUnitaryComplementDetWeight
  let D := G ∘ M
  have hD : Measurable D := hG.comp hM
  let f := schurFlagIntrinsicRegressionMap S q p
  let e (y : Y) := (p,y)
  have he : Measurable e := measurable_const.prodMk measurable_id
  have hm : Measurable f := (measurable_schurFlagIntrinsicRegressionMap S q).comp he
  let ν := schurFlagRegressionSampleLaw S q σ
  have hLaw : schurFlagRowRegression S q (σ := σ) p.1 p.2 = ν.map f :=
    schurFlagRowRegression_eq_intrinsic S q σ p.1 p.2 hU
  change (∫⁻ y, D (f y) ∂ν) = ∫⁻ y, D y ∂schurFlagRowRegression S q (σ := σ) p.1 p.2
  rw [hLaw]
  exact (lintegral_map (μ := ν) hD hm).symm

def schurFlagHaarDividedWeight (σ : ℝ≥0) (u : U) (z : Z) (v : P) : ℝ≥0∞ :=
  schurFlagRowConstraintDensity S q σ (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v) *
    schurFlagHaarDetMoment S q σ u z v

theorem measurable_schurFlagHaarDividedWeight (σ : ℝ≥0) :
    Measurable (fun p : (U × Z) × P ↦ schurFlagHaarDividedWeight S q σ p.1.1 p.1.2 p.2) :=
  ((measurable_schurFlagRowConstraintDensity S q σ).comp
    (((continuous_subtype_val.matrix_submatrix id Sum.inl).measurable.comp
      (measurable_fst.comp measurable_fst)).prodMk
      (continuous_schurFlagUpperOfSpectral.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
    (measurable_schurFlagHaarDetMoment S q σ)

def schurFlagHaarPhysicalDensity (σ : ℝ≥0) (z : Z) : ℝ≥0∞ :=
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) *
    (ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
      ∫⁻ v : P, ∫⁻ u, schurFlagHaarDividedWeight S q σ u z v ∂complexUnitaryHaar R)

set_option maxHeartbeats 2400000 in
theorem measurable_schurFlagHaarPhysicalDensity (σ : ℝ≥0) :
    Measurable (schurFlagHaarPhysicalDensity S q σ) := by
  let Ω := (Z × P) × U
  have hU : Measurable (fun p : Ω ↦ p.2) := measurable_snd
  have hZ : Measurable (fun p : Ω ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hP : Measurable (fun p : Ω ↦ p.1.2) := measurable_snd.comp measurable_fst
  let F (p : Ω) : (U × Z) × P := ((p.2,p.1.1),p.1.2)
  have hF : Measurable F := (hU.prodMk hZ).prodMk hP
  let B (p : (U × Z) × P) := schurFlagHaarDividedWeight S q σ p.1.1 p.1.2 p.2
  have hB : Measurable B := measurable_schurFlagHaarDividedWeight S q σ
  let Wd := B ∘ F
  have h : Measurable Wd := hB.comp hF
  have hz : Measurable (fun z : Z ↦ ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2)) := by
    have hc : Continuous (Matrix.vandermonde : Z → Matrix (Fin k) (Fin k) ℂ) :=
      continuous_matrix (fun i j ↦ (continuous_apply i).pow j.val)
    exact ENNReal.measurable_ofReal.comp ((hc.matrix_det.norm).pow 2).measurable
  have h₁ := h.lintegral_prod_right' (ν := complexUnitaryHaar R)
  have h₂ := h₁.lintegral_prod_right' (ν := (volume : Measure P))
  have he := (hz.mul h₂).const_mul (ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k))
  exact he

set_option maxHeartbeats 2200000 in
theorem bandSpectralFactorialIntensity_eq_withDensity_haarSchur
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    bandSpectralFactorialIntensity (matrixLaw W L) k 1 0 =
      volume.withDensity (schurFlagHaarPhysicalDensity S q σ) := by
  intro d S q σ
  apply Measure.ext_of_lintegral
  intro g hg
  let a := schurFlagSupportedPivotEmbedding S q
  let μ := complexUnitaryHaar R
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k)
  let w (u : U) (z : Z) (v : P) := schurFlagHaarDividedWeight S q σ u z v
  let D (z : Z) := ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2)
  let H (p : (U × Z) × P) := D p.1.2 * w p.1.1 p.1.2 p.2 * g p.1.2
  have hD : Measurable D := by
    have hc : Continuous (Matrix.vandermonde : Z → Matrix (Fin k) (Fin k) ℂ) :=
      continuous_matrix (fun i j ↦ (continuous_apply i).pow j.val)
    exact ENNReal.measurable_ofReal.comp ((hc.matrix_det.norm).pow 2).measurable
  have hH : Measurable H :=
    ((hD.comp (measurable_snd.comp measurable_fst)).mul (measurable_schurFlagHaarDividedWeight S q σ)).mul
      (hg.comp (measurable_snd.comp measurable_fst))
  have hG : (fun u : U ↦ ∫⁻ z : Z, ∫⁻ v : P, schurFlagHaarRegressedWeight S q σ u z v * g z)
      =ᵐ[μ] (fun u ↦ ∫⁻ z : Z, ∫⁻ v : P, H ((u,z),v)) := by
    filter_upwards [ae_haarFlag_rowPivots_ne_zero a] with u hu
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro v
    unfold H w schurFlagHaarDividedWeight schurFlagHaarRegressedWeight
    rw [schurFlagHaarDetMoment_eq_regression S q σ u z v hu]
  have hSwap (z : Z) :
      (∫⁻ u : U, (∫⁻ v : P, H ((u,z),v)) ∂μ) = ∫⁻ v : P, ∫⁻ u : U, H ((u,z),v) ∂μ := by
    have hc : Measurable (fun p : U × P ↦ H ((p.1,z),p.2)) :=
      hH.comp ((measurable_fst.prodMk (measurable_const (a := z))).prodMk measurable_snd)
    exact lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure P))
      (f := fun u v ↦ H ((u,z),v)) hc.aemeasurable
  rw [lintegral_bandSpectralFactorialIntensity_eq_haarSchurRegression h hkm hW hk g hg]
  change c * (∫⁻ u, (∫⁻ z : Z, ∫⁻ v : P, schurFlagHaarRegressedWeight S q σ u z v * g z) ∂μ) = _
  rw [lintegral_congr_ae hG]
  have hTonelli : (∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P, H ((u,z),v)) ∂μ) =
      ∫⁻ z : Z, ∫⁻ u : U, (∫⁻ v : P, H ((u,z),v)) ∂μ :=
    lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure Z))
      (f := fun u z ↦ ∫⁻ v : P, H ((u,z),v)) hH.lintegral_prod_right'.aemeasurable
  rw [hTonelli,lintegral_withDensity_eq_lintegral_mul _ (measurable_schurFlagHaarPhysicalDensity S q σ) hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [hSwap z]
  have hUnder (v : P) : (∫⁻ u : U, H ((u,z),v) ∂μ) = D z * (∫⁻ u : U, w u z v ∂μ) * g z := by
    let F (u : U) : (U × Z) × P := ((u,z),v)
    have hm : Measurable F := (measurable_id.prodMk measurable_const).prodMk measurable_const
    let Wd (p : (U × Z) × P) := w p.1.1 p.1.2 p.2
    have hWd : Measurable Wd := measurable_schurFlagHaarDividedWeight S q σ
    let f := Wd ∘ F
    have hf : Measurable f := hWd.comp hm
    change (∫⁻ u : U, D z * f u * g z ∂μ) = _
    rw [lintegral_mul_const _ (hf.const_mul _),lintegral_const_mul _ hf]
    rfl
  simp_rw [hUnder]
  have hMeasure : Measurable (fun v : P ↦ ∫⁻ u : U, w u z v ∂μ) := by
    let E (p : P × U) : (U × Z) × P := ((p.2,z),p.1)
    have he : Measurable E := (measurable_snd.prodMk measurable_const).prodMk measurable_fst
    let Wd (p : (U × Z) × P) := w p.1.1 p.1.2 p.2
    have hWd : Measurable Wd := measurable_schurFlagHaarDividedWeight S q σ
    change Measurable (fun v : P ↦ ∫⁻ u : U, (Wd ∘ E) (v,u) ∂μ)
    exact (hWd.comp he).lintegral_prod_right' (ν := μ)
  rw [lintegral_mul_const _ (hMeasure.const_mul _),lintegral_const_mul _ hMeasure]
  exact (mul_assoc _ _ _).symm

end NHBandPoisson
