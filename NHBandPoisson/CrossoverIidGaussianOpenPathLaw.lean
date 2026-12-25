module

public import NHBandPoisson.CrossoverFreeGaussianRingPathLimit
public import NHBandPoisson.CrossoverGaussianCompleteBlockPrefix
public import NHBandPoisson.CrossoverIndependentGaussianBridgeLaw
public import NHBandPoisson.GaussianIsotropicProduct

/-! The open path of independent Gaussian increments converges to
the unit-time Brownian path, represented by bridge plus endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal Matrix

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "E[" L "]" => EuclideanSpace ℝ (Fin L)

def crossoverIidGaussianOpenPathSample (l : ℕ) (x : Fin (l+1) → ℝ) : P :=
  quadraticOpenInterpolatedPath l (Real.sqrt (l+1 : ℕ))⁻¹ (WithLp.toLp 2 x)

theorem continuous_crossoverIidGaussianOpenPathSample (l : ℕ) : Continuous (crossoverIidGaussianOpenPathSample l) :=
  (quadraticOpenInterpolatedPath _ _).continuous.comp (PiLp.continuous_toLp 2 _)

theorem crossoverIidGaussianOpenPathSample_apply (l : ℕ) (x : Fin (l+1) → ℝ) (t : unitInterval) :
    crossoverIidGaussianOpenPathSample l x t = crossoverIidGaussianOpenGridEval l t x := rfl

def crossoverUnitBrownianOpenPathLaw : ProbabilityMeasure P :=
  (((crossoverBrownianBridgePathLaw 1).prod (crossoverGaussianEndpointLaw 1)).map openBulkPathFromEndpoint)

theorem flatScorePrecision_half (L : ℕ) :
    flatScorePrecision (1/2) L = (1/3 : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) := by
  ext i j
  simp only [flatScorePrecision, LinearMap.toMatrix'_apply, flatScoreLinear_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

theorem flatScorePrecision_half_inv (L : ℕ) :
    (flatScorePrecision (1/2) L)⁻¹ = (3 : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) := by
  apply Matrix.inv_eq_left_inv
  rw [flatScorePrecision_half, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  norm_num

theorem map_crossoverGaussianBlockLaw_scaled_eq_reference_half {L : ℕ} (hL : 0<L) :
    (crossoverGaussianBlockLaw L).map (fun x ↦ (Real.sqrt L)⁻¹ • (WithLp.toLp 2 x : E[L])) =
      quadraticRingReferenceGaussian (1/2) (3*(L:ℝ)) L := by
  let a := (Real.sqrt (L:ℝ))⁻¹
  let v : ℝ≥0 := ⟨(L:ℝ)⁻¹,inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  let f (x : Fin L → ℝ) (i : Fin L) := a*x i
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hF : (fun x : Fin L → ℝ ↦ a • (WithLp.toLp 2 x : E[L])) = (WithLp.toLp 2) ∘ f := rfl
  rw [hF, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hf]
  unfold quadraticRingReferenceGaussian
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hv : (3*(L:ℝ))⁻¹*3 = (v:ℝ) := by
    change (3*(L:ℝ))⁻¹*3 = (L:ℝ)⁻¹
    field_simp
  rw [flatScorePrecision_half_inv, smul_smul,
    hv]
  rw [multivariateGaussian_zero_isotropic_eq_pi v]
  congr 1
  have hs : (gaussianReal 0 1).map (fun y : ℝ ↦ a*y) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    change a^2 = (L:ℝ)⁻¹
    rw [show a = (Real.sqrt (L:ℝ))⁻¹ from rfl, inv_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
  change (Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)).map (fun x i ↦ (fun y : ℝ ↦ a*y) (x i)) = _
  rw [Measure.pi_map_pi (f := fun _ : Fin L ↦ fun y : ℝ ↦ a*y)
    (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
  simp only [hs]

theorem crossoverIidGaussianOpenPathSample_law (l : ℕ) :
    (crossoverGaussianBlockProbability (l+1)).map (crossoverIidGaussianOpenPathSample l) =
      crossoverFreeGaussianRingPathLaw (1/2) (3*(l+1:ℝ)) l := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  let R (x : Fin (l+1) → ℝ) := (Real.sqrt (l+1 : ℕ))⁻¹ • (WithLp.toLp 2 x : E[l+1])
  have hR : Measurable R := ((continuous_const_smul (Real.sqrt (l+1 : ℕ))⁻¹).comp
    (PiLp.continuous_toLp 2 (fun _ : Fin (l+1) ↦ ℝ))).measurable
  let S := quadraticOpenInterpolatedPath l 1
  have hS : Measurable S := S.continuous.measurable
  change (crossoverGaussianBlockLaw (l+1)).map (crossoverIidGaussianOpenPathSample l) =
    (quadraticRingReferenceGaussian (1/2) (3*(l+1:ℝ)) (l+1)).map S
  have hMap : (crossoverGaussianBlockLaw (l+1)).map R =
      quadraticRingReferenceGaussian (1/2) (3*(l+1:ℝ)) (l+1) := by
    have h := map_crossoverGaussianBlockLaw_scaled_eq_reference_half (L := l+1) (Nat.succ_pos l)
    change (crossoverGaussianBlockLaw (l+1)).map R =
      quadraticRingReferenceGaussian (1/2) (3*((l+1:ℕ):ℝ)) (l+1) at h
    rwa [Nat.cast_add, Nat.cast_one] at h
  rw [← hMap, Measure.map_map hS hR]
  congr 1
  funext x
  change quadraticOpenInterpolatedPath l _ (WithLp.toLp 2 x) = S (R x)
  unfold S R
  rw [quadraticOpenInterpolatedPath_map_const_mul, one_mul]

theorem tendsto_crossoverIidGaussianOpenPathLaw (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map (crossoverIidGaussianOpenPathSample (l n)))
      atTop (𝓝 crossoverUnitBrownianOpenPathLaw) := by
  let W (n : ℕ) := 3*(l n+1:ℝ)
  have hW (n : ℕ) : 0<W n := by dsimp [W]; positivity
  have hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 (1/3)) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1/3 : ℝ)) atTop (𝓝 (1/3))) using 1
    funext n
    unfold W
    have hn : 0<(l n+1:ℝ) := by positivity
    field_simp
  have h := tendsto_crossoverFreeGaussianRingPathLaw (fun _ ↦ 1/2) (q₀:=1/2) (δ:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) tendsto_const_nhds l hl W hW (by norm_num) hRatio
  have hT : (3*(1/3)/(2*(1-1/2)):ℝ) = 1 := by norm_num
  simp only [hT] at h
  exact h.congr fun n ↦ (crossoverIidGaussianOpenPathSample_law (l n)).symm

end NHBandPoisson
