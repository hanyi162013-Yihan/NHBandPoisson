module

public import NHBandPoisson.CrossoverRankOnePinTestIntensity
public import NHBandPoisson.CrossoverPalmDetRatio
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-! The complementary determinant ratio under the one-line Haar Palm
measure is controlled by the two-source intensity. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "M" => Matrix (Fin m) (Fin m) ℂ
variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Ω" => U × SchurFlagSplitRows S q
local notation "σ" => (6*(((1+k:ℕ):ℝ≥0)))⁻¹

def crossoverRankOnePinnedComplement (a : ℂ) (p : Ω) : M :=
  let Q := schurFlagUnitaryColumns p.1
  let U₀ := schurFlagComplementColumns p.1
  let A : Matrix (Fin 1) (Fin 1) ℂ := schurFlagUpperOfSpectral (fun _ ↦ a) 0
  U₀ᴴ*schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,A) p.2)*U₀

theorem measurable_crossoverRankOnePinnedComplement (a : ℂ) :
    Measurable (crossoverRankOnePinnedComplement d q a) := by
  let Q : U→Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns
  let V : U→Matrix R (Fin m) ℂ := schurFlagComplementColumns
  let A : Matrix (Fin 1) (Fin 1) ℂ := schurFlagUpperOfSpectral (fun _ ↦ a) 0
  let X (p : Ω) := schurFlagSplitRowsMatrix S q
    (schurFlagIntrinsicRegressionMap S q (Q p.1,A) p.2)
  have hQ : Measurable Q := (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hV : Measurable V := (continuous_subtype_val.matrix_submatrix id Sum.inr).measurable
  have hX : Measurable X := (measurable_schurFlagSplitRowsMatrix S q).comp
    ((measurable_schurFlagIntrinsicRegressionMap S q).comp
      (((hQ.comp measurable_fst).prodMk (measurable_const (a:=A))).prodMk measurable_snd))
  have hV' : Measurable (fun p : Ω ↦ V p.1) := hV.comp measurable_fst
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun p : Ω ↦ ((V p.1)ᴴ*X p*V p.1) i j)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  exact Finset.measurable_fun_sum _ (fun r _ ↦
    (Finset.measurable_fun_sum _ (fun s _ ↦
      (Complex.continuous_conj.measurable.comp hV'.eval_matrix).mul hX.eval_matrix)).mul
      hV'.eval_matrix)

def crossoverRankOnePinnedDet (a z : ℂ) (p : Ω) : ℂ :=
  (crossoverRankOnePinnedComplement d q a p-z • (1:M)).det

theorem measurable_crossoverRankOnePinnedDet (a z : ℂ) :
    Measurable (crossoverRankOnePinnedDet d q a z) :=
  ((continuous_id.sub (continuous_const (y:=z • (1:M)))).matrix_det.measurable).comp
    (measurable_crossoverRankOnePinnedComplement d q a)

def crossoverRankOnePinConstraint (a : ℂ) (u : U) : ℝ≥0∞ :=
  schurFlagRowConstraintDensity S q σ (schurFlagUnitaryColumns u)
    (schurFlagUpperOfSpectral (fun _ ↦ a) 0)

set_option maxHeartbeats 2400000 in
theorem measurable_crossoverRankOnePinConstraint (a : ℂ) :
    Measurable (crossoverRankOnePinConstraint d q a) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := schurFlagUpperOfSpectral (fun _ ↦ a) 0
  let Q : U→Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns
  have hQ : Measurable Q := (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  let g (u : U) : Matrix R (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ := (Q u,A)
  have hg : Measurable g := hQ.prodMk measurable_const
  let f (p : Matrix R (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ) : ℝ≥0∞ :=
    schurFlagRowConstraintDensity S q σ p.1 p.2
  have hf : Measurable f := measurable_schurFlagRowConstraintDensity S q σ
  have hc : Measurable (f ∘ g) := hf.comp hg
  change Measurable (f ∘ g)
  exact hc

def crossoverRankOneHaarPinMeasure (a : ℂ) : Measure Ω :=
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) •
    ((complexUnitaryHaar R).prod (schurFlagRegressionSampleLaw S q σ)).withDensity
      (fun p ↦ crossoverRankOnePinConstraint d q a p.1)

set_option maxHeartbeats 1400000 in
theorem ae_crossoverRankOneHaarPinMeasure_of_ae_fibres (a : ℂ) {P : Ω→Prop}
    (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ u ∂complexUnitaryHaar R, ∀ᵐ y ∂schurFlagRegressionSampleLaw S q σ, P (u,y)) :
    ∀ᵐ p ∂crossoverRankOneHaarPinMeasure d q a, P p := by
  let μ := complexUnitaryHaar R
  let ν := schurFlagRegressionSampleLaw S q σ
  let : SFinite ν := by unfold ν schurFlagRegressionSampleLaw; infer_instance
  let K (p : Ω) := crossoverRankOnePinConstraint d q a p.1
  have hProd : ∀ᵐ p ∂μ.prod ν,P p := (Measure.ae_prod_iff_ae_ae hP).mpr h
  have hAC : (μ.prod ν).withDensity K ≪ μ.prod ν := withDensity_absolutelyContinuous _ _
  have hAE : ∀ᵐ p ∂(μ.prod ν).withDensity K,P p :=
    (Measure.ae_le_iff_absolutelyContinuous.mpr hAC) hProd
  change ∀ᵐ p ∂(ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) • (μ.prod ν).withDensity K),
    P p
  exact Measure.ae_smul_measure hAE _

set_option maxHeartbeats 1100000 in
theorem lintegral_crossoverRankOneHaarPinMeasure_eq (a : ℂ)
    {g : Ω→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p,g p ∂crossoverRankOneHaarPinMeasure d q a)=
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ u : U,crossoverRankOnePinConstraint d q a u*
          ∫⁻ y,g (u,y) ∂schurFlagRegressionSampleLaw S q σ
          ∂complexUnitaryHaar R := by
  let μ := complexUnitaryHaar R
  let ν := schurFlagRegressionSampleLaw S q σ
  let : SFinite ν := by unfold ν schurFlagRegressionSampleLaw; infer_instance
  let K (p : Ω) := crossoverRankOnePinConstraint d q a p.1
  have hK : Measurable K := (measurable_crossoverRankOnePinConstraint d q a).comp measurable_fst
  change (∫⁻ p,g p ∂(ENNReal.ofReal _ • (μ.prod ν).withDensity K))=_
  rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ hK hg]
  congr 1
  rw [lintegral_prod _ (hK.mul hg).aemeasurable]
  apply lintegral_congr
  intro u
  have hGu : Measurable (fun y : SchurFlagSplitRows S q ↦ g (u,y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ y,crossoverRankOnePinConstraint d q a u*g (u,y) ∂ν)=_
  exact lintegral_const_mul _ hGu

set_option maxHeartbeats 1200000 in
theorem lintegral_crossoverRankOneHaarPinMeasure_testDet (a z : ℂ) :
    (∫⁻ p, ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a z p‖^2)
      ∂crossoverRankOneHaarPinMeasure d q a)=crossoverRankOnePinTestIntensity d q a z := by
  let F (p : Ω) := ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a z p‖^2)
  have hF : Measurable F := ((measurable_crossoverRankOnePinnedDet d q a z).norm.pow_const (2:ℕ)).ennreal_ofReal
  change (∫⁻ p,F p ∂crossoverRankOneHaarPinMeasure d q a)=_
  rw [lintegral_crossoverRankOneHaarPinMeasure_eq d q a hF]
  unfold crossoverRankOnePinTestIntensity
  congr 1
  apply lintegral_congr
  intro u
  unfold crossoverRankOnePinTestWeight crossoverRankOnePinTestDetMoment
  congr 1
  apply lintegral_congr
  intro x
  simp only [F,crossoverRankOnePinnedDet,crossoverRankOnePinnedComplement,
    schurFlagUnitaryComplementDetWeight,Fin.prod_univ_one,schurFlagComplementColumns_compress]

def crossoverRankOneComplementPalmMeasure (a : ℂ) : Measure Ω :=
  (crossoverRankOnePinTestIntensity d q a a)⁻¹ •
    (crossoverRankOneHaarPinMeasure d q a).withDensity
      (fun p ↦ ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a p‖^2))

theorem isProbabilityMeasure_crossoverRankOneComplementPalmMeasure {a : ℂ}
    (h0 : crossoverRankOnePinTestIntensity d q a a≠0)
    (hTop : crossoverRankOnePinTestIntensity d q a a≠⊤) :
    IsProbabilityMeasure (crossoverRankOneComplementPalmMeasure d q a) := by
  constructor
  unfold crossoverRankOneComplementPalmMeasure
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_crossoverRankOneHaarPinMeasure_testDet]
  exact ENNReal.inv_mul_cancel h0 hTop

theorem ae_crossoverRankOneComplementPalmMeasure_det_ne_zero (a : ℂ) :
    ∀ᵐ p ∂crossoverRankOneComplementPalmMeasure d q a, crossoverRankOnePinnedDet d q a a p≠0 :=
  Measure.ae_smul_measure
    (ae_pinDet_ne_zero_withDensity _ (measurable_crossoverRankOnePinnedDet d q a a)) _

/-- The tested Palm determinant ratio has the two-source numerator
and the one-point pin intensity as its upper bound. -/
theorem lintegral_crossoverRankOneComplementPalmMeasure_ratio_le (a z t : ℂ) :
    (∫⁻ p, ENNReal.ofReal (‖t*crossoverRankOnePinnedDet d q a z p/
        crossoverRankOnePinnedDet d q a a p‖^2) ∂crossoverRankOneComplementPalmMeasure d q a)≤
      (crossoverRankOnePinTestIntensity d q a a)⁻¹*
        (ENNReal.ofReal (‖t‖^2)*crossoverRankOnePinTestIntensity d q a z) := by
  unfold crossoverRankOneComplementPalmMeasure
  rw [lintegral_smul_measure]
  apply mul_le_mul' le_rfl
  rw [← lintegral_crossoverRankOneHaarPinMeasure_testDet]
  exact lintegral_crossoverPalmDetRatio_le _ (measurable_crossoverRankOnePinnedDet d q a a)
    (measurable_crossoverRankOnePinnedDet d q a z) t

end NHBandPoisson
