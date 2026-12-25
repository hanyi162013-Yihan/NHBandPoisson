module

public import NHBandPoisson.GinibreCanonicalOffChartMass
public import NHBandPoisson.GinibreRedistributedIntegrability
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Removing the measurable radial and angular charts from the
signed conditional determinant costs at most their absolute mass. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l m n : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "Haar" => ComplexUnitary F
local notation "Ω" => (J→M)×(J→Haar)

def ginibreRadialAngularRejected (q θ : ℝ) (B : Set M) : Set Ω :=
  {x | (∃ i,ginibreShiftedRadialField q x.1 i∈B) ∨ x.2∈ginibreAngularFieldFailure θ}

theorem measurableSet_ginibreRadialAngularRejected (q θ : ℝ) {B : Set M}
    (hB : MeasurableSet B) : MeasurableSet (ginibreRadialAngularRejected (l:=l) q θ B) := by
  let P₀ := {x : Ω | ∃ i,ginibreShiftedRadialField q x.1 i∈B}
  have hP : MeasurableSet P₀ := by
    rw [show P₀=⋃ i : J,(fun x : Ω ↦ ginibreShiftedRadialField q x.1 i)⁻¹' B by
      ext x; simp [P₀]]
    exact MeasurableSet.iUnion fun i ↦
      ((measurable_pi_apply i).comp ((measurable_ginibreShiftedRadialField q).comp measurable_fst)) hB
  exact hP.union (measurable_snd (measurableSet_ginibreAngularFieldFailure θ))

set_option maxHeartbeats 3000000 in
theorem ofReal_norm_schurFlagHaarDetMoment_sub_retained_le
    (d : R≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<k+n) (u : ComplexUnitary R)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ j,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) (schurFlagUnitaryColumns u) j).det≠0)
    (z : F→ℂ) (v : FlagLowerEntry k→ℂ) (q θ : ℝ) {B : Set M} (hB : MeasurableSet B) :
    let W : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let A := schurFlagUpperOfSpectral z v
    let Q := ginibreRingCanonicalAmplitude d u
    let U := ginibreRingCanonicalComplement d u
    let G (x : Ω) := ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n
    Integrable G (μ.prod ν) →
    ENNReal.ofReal ‖((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p (6*W)⁻¹ u z v).toReal:ℂ)
      -(∫ x in (ginibreRadialAngularRejected q θ B)ᶜ,G x ∂μ.prod ν)‖ ≤
      ginibreRingRedistributedOutsideSiteIntegral z A Q U q θ B n := by
  intro W μ ν A Q U G hG
  let bad := ginibreRadialAngularRejected (l:=l) q θ B
  have hbad : MeasurableSet bad := measurableSet_ginibreRadialAngularRejected q θ hB
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul (W:ℝ)⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hFull := coe_toReal_schurFlagHaarDetMoment_eq_redistributed_canonical d p hW u hMass hPivot z v
  change ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p (6*W)⁻¹ u z v).toReal:ℂ)=
    ∫ X,∫ Y,G (X,Y) ∂ν ∂μ at hFull
  rw [← integral_prod G hG] at hFull
  change ENNReal.ofReal ‖_-(∫ x in badᶜ,G x ∂μ.prod ν)‖≤_
  rw [hFull,← integral_add_compl hbad hG,add_sub_cancel_right]
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm (μ:=(μ.prod ν).restrict bad) G).trans_eq ?_
  rw [← lintegral_indicator hbad]
  have hm := (measurable_ginibreRingRedistributedIntegrand_pair z A Q U (n:=n)).enorm.indicator hbad
  rw [lintegral_prod_symm' _ hm]
  unfold ginibreRingRedistributedOutsideSiteIntegral
  simp only [μ,ν,W,Nat.cast_add]
  apply lintegral_congr
  intro Y
  apply lintegral_congr
  intro X
  have hEq : (X,Y)∈bad ↔ (∃ i,ginibreShiftedRadialField q X i∈B) ∨
      Y∈ginibreAngularFieldFailure θ := Iff.rfl
  by_cases h : (X,Y)∈bad <;> simp only [hEq] at h <;> simp [bad,ginibreRadialAngularRejected,h,ofReal_norm]

/-- The deleted conditional determinant contribution, integrated over
the actual Haar flag and the upper Schur entries. -/
def ginibreSchurHaarMarkedChartError
    (d : R≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (q θ t : ℝ) (B : Set M) (mark : ComplexUnitary R→ℝ≥0∞) : ℝ≥0∞ :=
  let W : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+n)*(l+1)) k)*
    ∫⁻ u : ComplexUnitary R,
      mark u*(if t≤schurFlagRingFrameAction d (schurFlagUnitaryColumns u) then
        ∫⁻ v : FlagLowerEntry k→ℂ,
          let A := schurFlagUpperOfSpectral z v
          let Q := ginibreRingCanonicalAmplitude d u
          let U := ginibreRingCanonicalComplement d u
          schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
            (6*W)⁻¹ (schurFlagUnitaryColumns u) A*
          ENNReal.ofReal ‖((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p
            (6*W)⁻¹ u z v).toReal:ℂ) -
            (∫ x : Ω in (ginibreRadialAngularRejected q θ B)ᶜ,
              ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n ∂μ.prod ν)‖
      else 0) ∂complexUnitaryHaar R

def ginibreSchurHaarChartError
    (d : R≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (q θ t : ℝ) (B : Set M) : ℝ≥0∞ :=
  ginibreSchurHaarMarkedChartError d p z q θ t B (fun _ ↦ 1)

theorem ginibreSchurHaarChartError_le_outsideSiteMass
    (d : R≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<k+n) (z : F→ℂ) (q θ t : ℝ) {B : Set M} (hB : MeasurableSet B)
    (hInt : let W : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
      let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : FlagLowerEntry k→ℂ,
        Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
          (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
          (μ.prod ν)) :
    ginibreSchurHaarChartError d p z q θ t B≤
      ginibreSchurOutsideSiteHaarMass d p z (ginibreRingCanonicalAmplitude d)
        (ginibreRingCanonicalComplement d) q θ t B := by
  unfold ginibreSchurHaarChartError ginibreSchurHaarMarkedChartError ginibreSchurOutsideSiteHaarMass
  simp only [one_mul]
  apply mul_le_mul' le_rfl
  apply lintegral_mono_ae
  filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right k n),
    ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ p),hInt] with u hMass hPivot hI
  split_ifs
  · apply lintegral_mono
    intro v
    exact mul_le_mul' le_rfl
      (ofReal_norm_schurFlagHaarDetMoment_sub_retained_le d p hW u hMass hPivot z v q θ hB (hI v))
  · exact le_rfl

/-- On each fixed microscopic source window, the signed Schur
formula changes by at most the inverse width after deleting the
radial and angular charts. -/
theorem exists_ginibreSchurHaarTubeError_le_inverse_width
    {k : ℕ} (hk : 0<k) {δ₀ Rmax r θ t : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1)
    (hR : 0≤Rmax) (hr : 0<r) (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t) :
    ∃ η W₀ : ℝ, 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 →
      W₀≤((k+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (a : ℂ) (z : Fin k→ℂ) {e : ℝ}, ‖a‖≤1 → 0≤e → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) →
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ρ := Rmax/Real.sqrt (W*L)
      e≤‖a‖+ρ → (∀ i,‖z i-a‖≤ρ) →
      ginibreSchurHaarChartError d p z (e^2) θ t (ginibreWishartOperatorTubeFailure k r)≤
        ENNReal.ofReal W⁻¹ := by
  obtain ⟨η,W₀,hη,hW₀,H⟩ := exists_ginibreSchurCanonicalOutsideTube_integrable_and_le_inverse_width
    hk hδ₀ hδ₁ hR hr hθ ht hExclude 0
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hW hRatio d p a z e ha he hBulk hz W L ρ he' hz'
  obtain ⟨hI,hMass⟩ := H hL hW hRatio d p a z ha he hBulk hz he' hz'
  have hw : 0<k+n := Nat.add_pos_left hk n
  have hI' : let w : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w k k)
      let ν := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar (Fin k))
      ∀ᵐ u : ComplexUnitary (Fin k⊕Fin m) ∂complexUnitaryHaar (Fin k⊕Fin m),
        ∀ v : FlagLowerEntry k→ℂ,
          Integrable (fun x : (Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)×
            (Fin (l+1)→ComplexUnitary (Fin k)) ↦ ginibreRingRedistributedIntegrand z
              (schurFlagUpperOfSpectral z v) (ginibreRingCanonicalAmplitude d u)
              (ginibreRingCanonicalComplement d u) x.1 x.2 n) (μ.prod ν) := by
    simpa only [NNReal.coe_natCast] using hI
  refine (ginibreSchurHaarChartError_le_outsideSiteMass d p hw z (e^2) θ t
    (measurableSet_ginibreWishartOperatorTubeFailure k r) hI').trans ?_
  simpa only [pow_zero,ENNReal.ofReal_one,mul_one] using hMass

theorem ginibreSchurHaarMarkedChartError_le
    (d : R≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (q θ t : ℝ) (B : Set M) (mark : ComplexUnitary R→ℝ≥0∞)
    {C : ℝ≥0∞} (hC : C≠⊤) (hMark : ∀ᵐ u ∂complexUnitaryHaar R,mark u≤C) :
    ginibreSchurHaarMarkedChartError d p z q θ t B mark≤
      ginibreSchurHaarChartError d p z q θ t B*C := by
  unfold ginibreSchurHaarChartError ginibreSchurHaarMarkedChartError
  simp only [one_mul]
  let m := complexUnitaryHaar R
  let S := ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+n)*(l+1)) k)
  let W : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let g (u : ComplexUnitary R) :=
    if t≤schurFlagRingFrameAction d (schurFlagUnitaryColumns u) then
      ∫⁻ v : FlagLowerEntry k→ℂ,
        schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
          (6*W)⁻¹ (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)*
        ENNReal.ofReal ‖((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p
          (6*W)⁻¹ u z v).toReal:ℂ)-
          (∫ x : Ω in (ginibreRadialAngularRejected q θ B)ᶜ,
            ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
              (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u)
              x.1 x.2 n ∂μ.prod ν)‖
    else 0
  change S*(∫⁻ u,mark u*g u ∂m)≤S*(∫⁻ u,g u ∂m)*C
  calc
    _ ≤ S*(∫⁻ u,C*g u ∂m) :=
      mul_le_mul' le_rfl (lintegral_mono_ae (hMark.mono fun _ hu ↦ mul_le_mul' hu le_rfl))
    _ = _ := by rw [lintegral_const_mul' _ _ hC]; ac_rfl

/-- The chart deletion estimate also allows any Haar flag mark bounded
by a fixed power of the matrix size. -/
theorem exists_ginibreSchurHaarMarkedTubeError_le_inverse_width
    {k : ℕ} (hk : 0<k) {δ₀ Rmax r θ t : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1)
    (hR : 0≤Rmax) (hr : 0<r) (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t) (b : ℕ) :
    ∃ η W₀ : ℝ, 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 →
      W₀≤((k+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (a : ℂ) (z : Fin k→ℂ) {e : ℝ}, ‖a‖≤1 → 0≤e → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) →
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ρ := Rmax/Real.sqrt (W*L)
      e≤‖a‖+ρ → (∀ i,‖z i-a‖≤ρ) →
      ∀ mark : ComplexUnitary (Fin k⊕Fin m)→ℝ≥0∞,
        (∀ᵐ u ∂complexUnitaryHaar (Fin k⊕Fin m),mark u≤ENNReal.ofReal ((W*L)^b)) →
        ginibreSchurHaarMarkedChartError d p z (e^2) θ t (ginibreWishartOperatorTubeFailure k r) mark≤
          ENNReal.ofReal W⁻¹ := by
  obtain ⟨η,W₀,hη,hW₀,H⟩ := exists_ginibreSchurCanonicalOutsideTube_integrable_and_le_inverse_width
    hk hδ₀ hδ₁ hR hr hθ ht hExclude b
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hW hRatio d p a z e ha he hBulk hz W L ρ he' hz' mark hMark
  obtain ⟨hI,hMass⟩ := H hL hW hRatio d p a z ha he hBulk hz he' hz'
  have hw : 0<k+n := Nat.add_pos_left hk n
  have hError := ginibreSchurHaarChartError_le_outsideSiteMass d p hw z (e^2) θ t
    (measurableSet_ginibreWishartOperatorTubeFailure k r) (by
      simpa only [NNReal.coe_natCast] using hI)
  exact (ginibreSchurHaarMarkedChartError_le d p z (e^2) θ t _ mark
    ENNReal.ofReal_ne_top hMark).trans ((mul_le_mul' hError le_rfl).trans hMass)

end NHBandPoisson
