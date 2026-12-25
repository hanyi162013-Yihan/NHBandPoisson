module

public import NHBandPoisson.CrossoverSpatialPinIntegrability

/-! The square Wishart polar formula uses the nonnegative part of a
conditional real determinant moment. Its bounded test responses are
controlled by the same full complex comparison. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])
local notation "G[" k "," l "]" => X[k,l] × (P[k] → ℂ)
local notation "Ω[" k "," l "]" => X[k,l] × ((P[k] → ℂ) × C[k,l])

def crossoverSpatialFrameStrictMeasure (k l W : ℕ) : Measure G[k,l] :=
  (ginibreFrameNormalizedTrueTangentMeasure k l W 0).prod
    ((ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] • (volume : Measure (P[k] → ℂ)))

theorem measurePreserving_crossoverSpatialPinProductAssoc (k l W : ℕ) :
    MeasurePreserving (MeasurableEquiv.prodAssoc : G[k,l] × C[k,l] ≃ᵐ Ω[k,l])
      ((crossoverSpatialFrameStrictMeasure k l W).prod (crossoverSpatialFullRadialAngularMeasure k l W))
      (crossoverSpatialPinProductMeasure k l W) := by
  let ν := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] • (volume : Measure (P[k] → ℂ))
  have : SFinite ν := by dsimp only [ν]; infer_instance
  exact measurePreserving_prodAssoc (ginibreFrameNormalizedTrueTangentMeasure k l W 0) ν
    (crossoverSpatialFullRadialAngularMeasure k l W)

def crossoverSpatialDividedResponse (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (p : G[k,l]) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ v : C[k,l], crossoverSpatialPinCoordinateWeight k l W ξ a (p.1,p.2,v)
    ∂crossoverSpatialFullRadialAngularMeasure k l W).re

theorem measurable_crossoverSpatialDividedResponse (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ) :
    Measurable (crossoverSpatialDividedResponse k l W ξ a) := by
  let f (v : G[k,l] × C[k,l]) := crossoverSpatialPinCoordinateWeight k l W ξ a (v.1.1,v.1.2,v.2)
  have hf : Measurable f :=
    (measurable_crossoverSpatialPinCoordinateWeight k l W ξ a).comp MeasurableEquiv.prodAssoc.measurable
  have hInt : Measurable (fun p ↦ ∫ v, f (p,v) ∂crossoverSpatialFullRadialAngularMeasure k l W) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  exact (Complex.continuous_re.measurable.comp hInt).ennreal_ofReal

private theorem ofReal_re_integral_le_ofReal_re_integral_add_error {T : Type*} [MeasurableSpace T]
    (μ : Measure T) {f g : T → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ENNReal.ofReal (∫ p, f p ∂μ).re ≤
      ENNReal.ofReal (∫ p, g p ∂μ).re + ∫⁻ p, ENNReal.ofReal ‖f p-g p‖ ∂μ := by
  let A := ∫ p, f p ∂μ
  let B := ∫ p, g p ∂μ
  have h := Complex.re_le_norm (A-B)
  rw [Complex.sub_re] at h
  have hAB : A.re ≤ B.re+‖A-B‖ := by linarith
  refine (ENNReal.ofReal_le_ofReal hAB).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  rw [ofReal_norm]
  change ‖A-B‖ₑ ≤ _
  unfold A B
  rw [← integral_sub hf hg]
  simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm (μ:=μ) (fun p ↦ f p-g p)

def crossoverSpatialDividedResponseTest (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (g : G[k,l] → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p, g p*crossoverSpatialDividedResponse k l W ξ a p ∂crossoverSpatialFrameStrictMeasure k l W

set_option maxHeartbeats 13000000 in
theorem crossoverSpatialDividedResponseTest_le_add_error (k l W : ℕ)
    (ξ : F[k] → ℂ) (a b : J[l] → ℂ) (g : G[k,l] → ℝ≥0∞) (hg : Measurable g)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hgB : ∀ p, g p ≤ M)
    (hIntA : Integrable (crossoverSpatialPinCoordinateWeight k l W ξ a) (crossoverSpatialPinProductMeasure k l W))
    (hIntB : Integrable (crossoverSpatialPinCoordinateWeight k l W ξ b) (crossoverSpatialPinProductMeasure k l W)) :
    crossoverSpatialDividedResponseTest k l W ξ a g ≤ crossoverSpatialDividedResponseTest k l W ξ b g +
      M*(∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p -
        crossoverSpatialPinCoordinateWeight k l W ξ b p‖ ∂crossoverSpatialPinProductMeasure k l W) := by
  let ζ := crossoverSpatialFrameStrictMeasure k l W
  let η := crossoverSpatialFullRadialAngularMeasure k l W
  let w (s : J[l] → ℂ) (p : G[k,l] × C[k,l]) :=
    crossoverSpatialPinCoordinateWeight k l W ξ s (p.1.1,p.1.2,p.2)
  have : IsFiniteMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W 0) :=
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W 0).trans_lt ENNReal.one_lt_top⟩
  have : SFinite ζ := by unfold ζ crossoverSpatialFrameStrictMeasure; infer_instance
  have hW (s : J[l] → ℂ) : Measurable (w s) :=
    (measurable_crossoverSpatialPinCoordinateWeight k l W ξ s).comp MeasurableEquiv.prodAssoc.measurable
  let err (p : G[k,l] × C[k,l]) := ENNReal.ofReal ‖w a p-w b p‖
  let E (p : G[k,l]) := ∫⁻ v, err (p,v) ∂η
  have he : Measurable err := ((hW a).sub (hW b)).norm.ennreal_ofReal
  have hE : Measurable E := he.lintegral_prod_right'
  have m := measurePreserving_crossoverSpatialPinProductAssoc k l W
  have hA := (m.integrable_comp_of_integrable hIntA).prod_right_ae
  have hB := (m.integrable_comp_of_integrable hIntB).prod_right_ae
  let F₀ (p : G[k,l]) := g p*crossoverSpatialDividedResponse k l W ξ b p
  have hF₀ : Measurable F₀ := hg.mul (measurable_crossoverSpatialDividedResponse k l W ξ b)
  have hBound : ∀ᵐ p ∂ζ,
      g p*crossoverSpatialDividedResponse k l W ξ a p ≤ F₀ p + M*E p := by
    filter_upwards [hA,hB] with p hpA hpB
    have h := ofReal_re_integral_le_ofReal_re_integral_add_error η hpA hpB
    change crossoverSpatialDividedResponse k l W ξ a p ≤ crossoverSpatialDividedResponse k l W ξ b p + E p at h
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul' (hgB p) le_rfl)
  let e (p : Ω[k,l]) := ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p -
    crossoverSpatialPinCoordinateWeight k l W ξ b p‖
  have hme : Measurable e := ((measurable_crossoverSpatialPinCoordinateWeight k l W ξ a).sub
    (measurable_crossoverSpatialPinCoordinateWeight k l W ξ b)).norm.ennreal_ofReal
  change (∫⁻ p, g p*crossoverSpatialDividedResponse k l W ξ a p ∂ζ) ≤
    (∫⁻ p, F₀ p ∂ζ) + M*(∫⁻ p, e p ∂crossoverSpatialPinProductMeasure k l W)
  refine (lintegral_mono_ae hBound).trans_eq ?_
  rw [lintegral_add_left hF₀, lintegral_const_mul' _ _ hM]
  have hEq : (∫⁻ p, E p ∂ζ) = ∫⁻ p, e p ∂crossoverSpatialPinProductMeasure k l W := by
    change (∫⁻ p, ∫⁻ v, err (p,v) ∂η ∂ζ) = _
    rw [← lintegral_prod _ he.aemeasurable]
    exact m.lintegral_comp hme
  rw [hEq]

set_option maxHeartbeats 9500000 in
theorem crossoverSpatialDividedResponseTest_le_mass (k l W : ℕ)
    (ξ : F[k] → ℂ) (a : J[l] → ℂ) (g : G[k,l] → ℝ≥0∞)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hgB : ∀ p, g p ≤ M) :
    crossoverSpatialDividedResponseTest k l W ξ a g ≤
      M*(∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p‖
        ∂crossoverSpatialPinProductMeasure k l W) := by
  let ζ := crossoverSpatialFrameStrictMeasure k l W
  let η := crossoverSpatialFullRadialAngularMeasure k l W
  let e (p : Ω[k,l]) := ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p‖
  let f (p : G[k,l] × C[k,l]) := e (p.1.1,p.1.2,p.2)
  let E (p : G[k,l]) := ∫⁻ v, f (p,v) ∂η
  have he : Measurable e := (measurable_crossoverSpatialPinCoordinateWeight k l W ξ a).norm.ennreal_ofReal
  have hf : Measurable f := he.comp MeasurableEquiv.prodAssoc.measurable
  have hE : Measurable E := hf.lintegral_prod_right'
  have hBound (p : G[k,l]) : crossoverSpatialDividedResponse k l W ξ a p ≤ E p := by
    let v (q : C[k,l]) := crossoverSpatialPinCoordinateWeight k l W ξ a (p.1,p.2,q)
    have heq : E p = ∫⁻ q, ‖v q‖ₑ ∂η := by
      unfold E f e
      simp only [ofReal_norm, v]
    rw [heq]
    unfold crossoverSpatialDividedResponse
    exact ((ENNReal.ofReal_le_ofReal (Complex.re_le_norm (∫ q, v q ∂η))).trans_eq
      (ofReal_norm _)).trans (enorm_integral_le_lintegral_enorm v)
  change (∫⁻ p, g p*crossoverSpatialDividedResponse k l W ξ a p ∂ζ) ≤ _
  refine (lintegral_mono (fun p ↦ mul_le_mul' (hgB p) (hBound p))).trans_eq ?_
  rw [lintegral_const_mul' _ _ hM]
  congr 1
  change (∫⁻ p, ∫⁻ q, f (p,q) ∂η ∂ζ) = _
  rw [← lintegral_prod _ hf.aemeasurable]
  exact (measurePreserving_crossoverSpatialPinProductAssoc k l W).lintegral_comp he

set_option maxHeartbeats 11000000 in
theorem crossoverSpatialDividedResponseTest_toReal_abs_sub_le (k l W : ℕ)
    (ξ : F[k] → ℂ) (a b : J[l] → ℂ) (g : G[k,l] → ℝ≥0∞) (hg : Measurable g)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hgB : ∀ p, g p ≤ M)
    (hIntA : Integrable (crossoverSpatialPinCoordinateWeight k l W ξ a) (crossoverSpatialPinProductMeasure k l W))
    (hIntB : Integrable (crossoverSpatialPinCoordinateWeight k l W ξ b) (crossoverSpatialPinProductMeasure k l W)) :
    |(crossoverSpatialDividedResponseTest k l W ξ a g).toReal -
      (crossoverSpatialDividedResponseTest k l W ξ b g).toReal| ≤
      M.toReal*(∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p -
        crossoverSpatialPinCoordinateWeight k l W ξ b p‖ ∂crossoverSpatialPinProductMeasure k l W).toReal := by
  let μ := crossoverSpatialPinProductMeasure k l W
  let A := crossoverSpatialDividedResponseTest k l W ξ a g
  let B := crossoverSpatialDividedResponseTest k l W ξ b g
  let D := ∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p -
    crossoverSpatialPinCoordinateWeight k l W ξ b p‖ ∂μ
  have finite {s : J[l] → ℂ} (hs : Integrable (crossoverSpatialPinCoordinateWeight k l W ξ s) μ) :
      crossoverSpatialDividedResponseTest k l W ξ s g ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hM
      ((hasFiniteIntegral_iff_norm _).mp hs.2).ne)
      (crossoverSpatialDividedResponseTest_le_mass k l W ξ s g hM hgB)
  have hD : M*D ≠ ⊤ := ENNReal.mul_ne_top hM ((hasFiniteIntegral_iff_norm _).mp (hIntA.sub hIntB).2).ne
  have hAB : A ≤ B + M*D :=
    crossoverSpatialDividedResponseTest_le_add_error k l W ξ a b g hg hM hgB hIntA hIntB
  have hBA : B ≤ A + M*D := by
    have h := crossoverSpatialDividedResponseTest_le_add_error k l W ξ b a g hg hM hgB hIntB hIntA
    simpa only [norm_sub_rev (crossoverSpatialPinCoordinateWeight k l W ξ b _)
      (crossoverSpatialPinCoordinateWeight k l W ξ a _)] using h
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite hIntB,hD⟩) hAB
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite hIntA,hD⟩) hBA
  rw [ENNReal.toReal_add (finite hIntB) hD,ENNReal.toReal_mul] at h₁
  rw [ENNReal.toReal_add (finite hIntA) hD,ENNReal.toReal_mul] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end NHBandPoisson
