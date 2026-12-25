module

public import NHBandPoisson.CrossoverArcSpatialBorderLocalization
public import NHBandPoisson.CrossoverArcPalmLocationMoment

/-! A two-function continuous location partition bounds the mixed
zero-field frame moment by four calibrated diagonal moments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "J" => Fin (l+1)
local notation "P" => C(unitInterval,ℝ)

def crossoverArcSpatialMarkedBorderProduct
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (ε : ℂ) (β g b : J→ℂ) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let a (i : R) := β (d i).1
  let D (u : U) := crossoverArcSchurSpatialPinDensity d q γ a u
  let V (g : J→ℂ) (u : U) :=
    crossoverArcSpatialBorderSquaredMoment d q γ a a u (crossoverArcWeightedPinColumn d g u)
  ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ u : U,D u*(V g u^(1/2:ℝ)*V b u^(1/2:ℝ)) ∂complexUnitaryHaar R

theorem crossoverArcSpatialMarkedBorderProduct_le_location
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (ε : ℂ) (β g b : J→ℂ)
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
    let φ (f : P) (x : Fin l→ℝ) := ENNReal.ofReal (crossoverArcPalmLocationTest f
      (unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath x)))
    let M (g : J→ℂ) (f : P) := crossoverArcSpatialCompanionDensityMarkedPathTest h hm β g ε 0 0 (φ f)
    crossoverArcSpatialMarkedBorderProduct h hm ε β g b ≤
      (M g f)^(1/2:ℝ)*(M b f)^(1/2:ℝ)+(M g (1-f))^(1/2:ℝ)*(M b (1-f))^(1/2:ℝ) := by
  intro φ M
  let d := schurFlagRingLayout h hm
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let a (i : R) := β (d i).1
  let μ : Measure U := complexUnitaryHaar R
  let D (u : U) := crossoverArcSchurSpatialPinDensity d q γ a u
  let V (g : J→ℂ) (u : U) :=
    crossoverArcSpatialBorderSquaredMoment d q γ a a u (crossoverArcWeightedPinColumn d g u)
  let A (u : U) := crossoverArcLogFreeReadout (crossoverRankOneSchurBlockMass d u)
  let F (j : Bool) := if j then 1-f else f
  let ω (j : Bool) (u : U) := φ (F j) (A u)
  let c := ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)
  have hV (g : J→ℂ) : Measurable (V g) := by
    apply measurable_crossoverArcSpatialBorderSquaredMoment_family d q γ measurable_const measurable_const
      _ measurable_id
    refine Measurable.of_eval fun i ↦ ?_
    exact (measurable_subtype_coe.eval_matrix (i:=i) (j:=Sum.inl 0)).const_mul _
  have hD : Measurable D :=
    measurable_crossoverArcSchurSpatialPinDensity_family d q γ measurable_const measurable_id
  have hA : Measurable A := by
    refine Measurable.of_eval fun i ↦ ?_
    have hS := measurable_crossoverRankOneSchurBlockMass d
    exact (Real.measurable_log.comp (hS.eval (a:=_))).sub (Real.measurable_log.comp (hS.eval (a:=_)))
  have hF (j : Bool) : Measurable (ω j) :=
    ((continuous_crossoverArcPalmLocationTest (F j)).measurable.comp
      ((continuous_unitIntervalNormalizedExponentialPath 1).measurable.comp
        (continuous_crossoverRankOneFreeLogPath.measurable.comp hA))).ennreal_ofReal
  have hSum (u : U) : ∑ j,ω j u=1 := by
    rw [Fintype.sum_bool,add_comm]
    let p := unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath (A u))
    change ENNReal.ofReal (crossoverArcPalmLocationTest f p)+
      ENNReal.ofReal (crossoverArcPalmLocationTest (1-f) p)=1
    rw [← ENNReal.ofReal_add (crossoverArcPalmLocationTest_nonneg _ _) (crossoverArcPalmLocationTest_nonneg _ _),
      add_crossoverArcPalmLocationTest_compl f p hf hf₁
        (fun _ ↦ (unitIntervalNormalizedExponentialPath_pos 1 _ _).le)
        (unitIntervalPathMean_normalizedExponentialPath 1 _),ENNReal.ofReal_one]
  have hBound := lintegral_crossoverArc_sqrt_product_le_sum_location_moments μ
    hD (hV g) (hV b) ω hF hSum
  have hM (g : J→ℂ) (j : Bool) : M g (F j) = c*(∫⁻ u,(D u*ω j u)*V g u ∂μ) := by
    unfold M crossoverArcSpatialCompanionDensityMarkedPathTest
    refine congrArg (fun z ↦ c*z) (lintegral_congr fun u ↦ ?_)
    simp only [mul_zero,zero_mul,add_zero,Complex.exp_zero,norm_one,one_pow,ENNReal.ofReal_one,one_mul]
    change ω j u*(D u*V g u)=(D u*ω j u)*V g u
    ac_rfl
  have hC (x y : ℝ≥0∞) :
      c*(x^(1/2:ℝ)*y^(1/2:ℝ))=(c*x)^(1/2:ℝ)*(c*y)^(1/2:ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg c x (by norm_num),ENNReal.mul_rpow_of_nonneg c y (by norm_num)]
    rw [show (c^(1/2:ℝ)*x^(1/2:ℝ))*(c^(1/2:ℝ)*y^(1/2:ℝ))=
      (c^(1/2:ℝ)*c^(1/2:ℝ))*(x^(1/2:ℝ)*y^(1/2:ℝ)) by ac_rfl]
    rw [← sq,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,
      ENNReal.rpow_one]
  change c*(∫⁻ u,D u*(V g u^(1/2:ℝ)*V b u^(1/2:ℝ)) ∂μ)≤_
  apply (mul_le_mul' le_rfl hBound).trans_eq
  rw [Finset.mul_sum]
  simp_rw [hC,← hM]
  rw [Fintype.sum_bool,add_comm]
  rfl

end NHBandPoisson
