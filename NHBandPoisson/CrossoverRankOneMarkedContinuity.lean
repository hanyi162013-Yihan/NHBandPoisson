module

public import NHBandPoisson.CrossoverRankOneMarkedPalm

/-! Continuity of the one-point marked intensity in the bulk source. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "Z" => Fin 1 → ℂ
local notation "V" => FlagLowerEntry 1 → ℂ
local notation "P" => C(unitInterval,ℝ)

private theorem crossoverRankOneHaarProfileWeight_le_domination
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (u : U)
    (hu : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0)
    (a : ℂ) :
    crossoverRankOneHaarProfileWeight d q a u ≤
      ENNReal.ofReal ((((1+k:ℕ):ℝ)/Real.pi)^((l+1)*(1+k))) *
        schurFlagDividedDominationConstant d q * schurFlagHaarCovarianceReciprocal d u := by
  unfold crossoverRankOneHaarProfileWeight schurFlagHaarDividedWeight
  rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q (by omega : 0<1+k) _ _ hu,
    one_mul,mul_div_assoc,ENNReal.ofReal_mul (by positivity),mul_assoc]
  have h := schurFlagFiniteFlagWeight_le_domination d q (by omega : 0<1+k) u (fun _ ↦ a) (0:V) hu
  dsimp only at h
  have hV : directionLengthSq (0:V)=0 := by rw [directionLengthSq]; simp
  rw [hV,mul_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one] at h
  rw [mul_assoc]
  exact mul_le_mul' le_rfl h

set_option maxHeartbeats 1000000 in
private theorem continuous_crossoverRankOneHaarProfileWeight_of_regular
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (u : U)
    (hu : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    Continuous (fun a : ℂ ↦ crossoverRankOneHaarProfileWeight d q a u) := by
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let W := ((1+k:ℕ):ℝ)
  let Q := schurFlagUnitaryColumns u
  let T (a : ℂ) : Z × V := ((fun _ ↦ a),0)
  let K (a : ℂ) := schurFlagUpperOfSpectral (T a).1 (T a).2
  let F (a : ℂ) := ENNReal.ofReal ((W/Real.pi)^((l+1)*(1+k)) *
    Real.exp (-W*schurFlagRingSchurCost d Q (K a))/
      ∏ i : J,(schurFlagRingBlockCovariance d Q i).det.re^(1+k))
  let G (a : ℂ) := schurFlagHaarDetMoment S q σ u (T a).1 (T a).2
  have hT : Continuous T := (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const
  have hK : Continuous K := continuous_schurFlagUpperOfSpectral.comp hT
  have hE := ((continuous_schurFlagRingSchurCost_fixedFrame d Q).comp hK).const_mul (-W)
  have hF : Continuous F := ENNReal.continuous_ofReal.comp
    ((Real.continuous_exp.comp hE).const_mul _ |>.div_const _)
  have hG : Continuous G := (continuous_schurFlagHaarDetMoment_of_fullRank d q
    (by omega : 0<1+k) σ u hu).comp hT
  have hGfin (a : ℂ) : G a≠⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (schurFlagComplementGaussianMoment_ne_top S q σ) ENNReal.ofReal_ne_top)
    (schurFlagHaarDetMoment_le_poly_cost d q (by omega : 0<1+k) σ u (T a).1 (T a).2 hu)
  have hId (a : ℂ) : crossoverRankOneHaarProfileWeight d q a u=F a*G a := by
    unfold crossoverRankOneHaarProfileWeight schurFlagHaarDividedWeight
    rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q (by omega : 0<1+k) _ _ hu,one_mul]
  have hc : Continuous (fun a ↦ F a*G a) :=
    hF.ennreal_mul hG (fun a ↦ Or.inr (hGfin a)) (fun _ ↦ Or.inr ENNReal.ofReal_ne_top)
  exact hc.congr (fun a ↦ (hId a).symm)

set_option maxHeartbeats 1500000 in
/-- Bounded measurable tests of the frame retain the continuous
version of the spectral intensity. -/
theorem continuous_lintegral_crossoverRankOneHaarProfileWeight_mul
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (hW : schurFlagRegularityMinWidth 1≤1+k)
    {H : U → ℝ≥0∞} (hH : Measurable H) {B : ℝ≥0∞} (hB : B≠⊤) (hBound : ∀ u,H u≤B) :
    Continuous (fun a : ℂ ↦ ∫⁻ u,crossoverRankOneHaarProfileWeight d q a u*H u ∂complexUnitaryHaar R) := by
  let w := Module.finrank ℝ (HermitianMatrixCoordinates 1)+1+1
  have hw : 6*w≤1+k := hW
  have hRank : Module.finrank ℝ (HermitianMatrixCoordinates 1)<w+1 := by unfold w; omega
  have hInv := lintegral_schurFlagHaarCovarianceReciprocal_ne_top d hL hw
    (show 1≤2*w by unfold w; omega) hRank
  let c := (ENNReal.ofReal ((((1+k:ℕ):ℝ)/Real.pi)^((l+1)*(1+k))) *
    schurFlagDividedDominationConstant d q)*B
  let D (u : U) := c*schurFlagHaarCovarianceReciprocal d u
  have hc : c≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (schurFlagDividedDominationConstant_ne_top d q)) hB
  have hD : (∫⁻ u,D u ∂complexUnitaryHaar R)≠⊤ := by
    unfold D
    rw [lintegral_const_mul _ (measurable_schurFlagHaarCovarianceReciprocal d)]
    exact ENNReal.mul_ne_top hc hInv
  have hReg := ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ q)
  have hDom (a : ℂ) : ∀ᵐ u ∂complexUnitaryHaar R,crossoverRankOneHaarProfileWeight d q a u*H u≤D u := by
    filter_upwards [hReg] with u hu
    exact (mul_le_mul' (crossoverRankOneHaarProfileWeight_le_domination d q u hu a) (hBound u)).trans_eq
      (by unfold D c; ac_rfl)
  apply continuous_iff_continuousAt.mpr
  intro a
  exact tendsto_lintegral_filter_of_dominated_convergence D
    (Eventually.of_forall fun a ↦ (measurable_crossoverRankOneHaarProfileWeight d q a).mul hH)
    (Eventually.of_forall hDom) hD (hReg.mono fun u hu ↦
      ((ENNReal.continuous_mul_const ((lt_of_le_of_lt (hBound u) (lt_top_iff_ne_top.mpr hB)).ne)).comp
        (continuous_crossoverRankOneHaarProfileWeight_of_regular d q u hu)).tendsto a)

theorem continuous_lintegral_crossoverRankOneHaarLatticeProfileMeasure
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (hW : schurFlagRegularityMinWidth 1≤1+k)
    {g : P → ℝ≥0∞} (hg : Measurable g) {B : ℝ≥0∞} (hB : B≠⊤) (hBound : ∀ p,g p≤B) :
    Continuous (fun a : ℂ ↦ ∫⁻ p,g p ∂crossoverRankOneHaarLatticeProfileMeasure d q a) := by
  let H := g ∘ crossoverRankOneLatticeProfileOfMasses ∘ crossoverRankOneSchurBlockMass d
  have hH : Measurable H := hg.comp (measurable_crossoverRankOneLatticeProfileOfMasses.comp
    (measurable_crossoverRankOneSchurBlockMass d))
  have hCont := continuous_lintegral_crossoverRankOneHaarProfileWeight_mul d q hL hW hH hB
    (fun u ↦ hBound (crossoverRankOneLatticeProfileOfMasses (crossoverRankOneSchurBlockMass d u)))
  exact hCont.congr (fun a ↦ (lintegral_crossoverRankOneHaarLatticeProfileMeasure d q a hg).symm)

end NHBandPoisson
