module

public import NHBandPoisson.GinibreRetainedGramTangentIntegral
public import NHBandPoisson.GinibreSoftAngularExclusion

/-! The smooth retained conditional determinant has an exact
positive-frame integral with the original Schur prefactors. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "R" => F⊕Fin m
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "Ω" => (J→M)×(J→G)
local notation "V" => (J→M)×T

def ginibreRadialRetainedField (q : ℝ) (D : Set M) : Set Ω :=
  {x | ∀ i,ginibreShiftedRadialField q x.1 i∉D}

theorem measurableSet_ginibreRadialRetainedField (q : ℝ) {D : Set M} (hD : MeasurableSet D) :
    MeasurableSet (ginibreRadialRetainedField (l:=l) q D) := by
  rw [show ginibreRadialRetainedField (l:=l) q D=
    ⋂ i : J,{x : Ω | ginibreShiftedRadialField q x.1 i∉D} by ext x; simp [ginibreRadialRetainedField]]
  exact MeasurableSet.iInter fun i ↦
    ((((measurable_pi_apply i).comp (measurable_ginibreShiftedRadialField q)).comp measurable_fst) hD).compl

def ginibreSchurGramSoftRetainedMoment (z : F→ℂ) (q : ℝ) (D : Set M) (n : ℕ)
    (χ : (J→G)→ℝ) (B : J→M) (t : T) : ℂ :=
  let W := ((k+1+n:ℕ):ℝ)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  ∫ x : Ω in ginibreRadialRetainedField q D,(χ x.2:ℂ)*
    ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z t)
      (ginibreGramBlockAmplitude B) (ginibreGramBlockComplement B) x.1 x.2 n ∂μ.prod ν

theorem measurable_ginibreSchurGramSoftRetainedMoment (z : F→ℂ) (q : ℝ) (D : Set M) (n : ℕ)
    (χ : (J→G)→ℝ) (hχ : Measurable χ) :
    Measurable (fun p : V ↦ ginibreSchurGramSoftRetainedMoment z q D n χ p.1 p.2) := by
  let W := ((k+1+n:ℕ):ℝ)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let μ₀ := (μ.prod ν).restrict (ginibreRadialRetainedField q D)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W (k+1) (k+1)) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul W⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let _ : SFinite μ₀ := by unfold μ₀; infer_instance
  let S := V×Ω
  have hA : Measurable (fun s : S ↦ schurFlagUpperOfSpectral z s.1.2) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp
      (measurable_const.prodMk (measurable_snd.comp measurable_fst))
  have hB : Measurable (fun s : S ↦ s.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun s : S ↦ s.2.2) := measurable_snd.comp measurable_snd
  have hG := measurable_ginibreRingRedistributedIntegrand_of_measurable z hA
    (measurable_ginibreGramBlockAmplitude.comp hB) (measurable_ginibreGramBlockComplement.comp hB)
    (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : S→Ω))) hy n
  exact (((Complex.measurable_ofReal.comp (hχ.comp hy)).mul hG).stronglyMeasurable.integral_prod_right'
    (ν:=μ₀)).measurable

set_option maxHeartbeats 7500000 in
theorem integral_ginibreCanonicalSoftRetainedGram_eq_normalizedTangent
    (d : R≃Site (k+1+n) (l+1))
    (pv : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : F→ℂ) (qRad : ℝ) (D : Set M) (χ : (J→G)→ℝ) (hχ : Measurable χ)
    {C : Set (J→M)} (hC : MeasurableSet C)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let ν := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
    let η := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    let w (p : V) := by
      classical
      exact if p.1∈C then ginibreSchurGramSoftRetainedMoment z qRad D n χ p.1 p.2 else (0:ℂ)
    (∫ u,(∫ v : T,
        (schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) pv
          ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal •
        (by classical
            exact if B u∈C then
              ∫ x : Ω in ginibreRadialRetainedField qRad D,(χ x.2:ℂ)*
                ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
                  (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u)
                  x.1 x.2 n ∂μ.prod η
            else (0:ℂ))) ∂complexUnitaryHaar R) =
      ((((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
        Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal) •
        ∫ x,ginibreSchurMassShiftedTriangularIntegral W q z w
          (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))) ∂ν := by
  classical
  intro W N K P ν μ η B w
  have hW : 0<W := by unfold W; omega
  have hw : Measurable w := Measurable.ite (measurable_fst hC)
    (measurable_ginibreSchurGramSoftRetainedMoment z qRad D n χ hχ) measurable_const
  have hMain := integral_schurFlagHaarRowDensity_eq_simplex_for_complex_gram_test d pv hW hL z w hw
  dsimp only at hMain
  change (∫ u,(∫ v : T,
    (schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) pv
      ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal •
      w (B u,v)) ∂complexUnitaryHaar R)=_
  rw [hMain,integral_ginibreSchurSimplex_recenter_eq_tangent k l W hq hδ hδ' hBulk hW z w hw]
  let μ₀ := ginibreFrameTrueTangentMeasure k l W q
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  have hP : P=Z*μ₀ univ := by
    unfold μ₀ ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood W hq hδ hδ' hBulk hW
  have hν : μ₀=(μ₀ univ) • ν := by
    change μ₀=(μ₀ univ) • ((μ₀ univ)⁻¹ • μ₀)
    rw [smul_smul,ENNReal.mul_inv_cancel hν₀ hν₁,one_smul]
  have hν' : ginibreFrameTrueTangentMeasure k l W q=(μ₀ univ) • ν := hν
  conv_lhs => rw [hν',integral_smul_measure]
  simp only [hP,K,ENNReal.toReal_mul,smul_smul,mul_assoc]
  rfl

end NHBandPoisson
