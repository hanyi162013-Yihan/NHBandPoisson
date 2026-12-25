module

public import NHBandPoisson.CyclicGaussianPathBoundaryError
public import NHBandPoisson.CyclicGaussianInnovationBounds

/-! A Gaussian ring path and an independent-increment Gaussian bridge
can be generated from one Gaussian vector. Their uniform difference is
controlled by a single maximum of the inputs. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

def ringIidGaussianPathSample (k : ℕ) (x : Fin (k + 1) → ℝ) : C(unitInterval, ℝ) :=
  quadraticRingInterpolatedPath (k + 1) (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ (WithLp.toLp 2 x)

theorem continuous_ringIidGaussianPathSample (k : ℕ) : Continuous (ringIidGaussianPathSample k) :=
  (quadraticRingInterpolatedPath _ _).continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) ↦ ℝ))

def ringCyclicGaussianPathSample (κ ρ : ℝ) (k : ℕ) (x : Fin (k + 1) → ℝ) : C(unitInterval, ℝ) :=
  (Real.sqrt κ)⁻¹ • ringIidGaussianPathSample k ((cyclicInnovationMatrix ρ (k + 1))⁻¹ *ᵥ x)

theorem continuous_ringCyclicGaussianPathSample (κ ρ : ℝ) (k : ℕ) :
    Continuous (ringCyclicGaussianPathSample κ ρ k) := by
  have hC : Continuous (fun x : Fin (k + 1) → ℝ ↦ (cyclicInnovationMatrix ρ (k + 1))⁻¹ *ᵥ x) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact ((continuous_ringIidGaussianPathSample k).comp hC).const_smul (Real.sqrt κ)⁻¹

theorem quadraticRingInterpolatedPathLaw_eq_cyclicGaussianSample {q κ ρ W : ℝ}
    (hκ : 0 < κ) (hρ : |ρ| < 1) (hd : κ * (1 + ρ ^ 2) = (4 - 2 * q) / 9)
    (hb : κ * ρ = (2 * q - 1) / 9) (hW : 0 < W) (k : ℕ) :
    (quadraticRingInterpolatedPathLaw q W (k + 1) : Measure C(unitInterval, ℝ)) =
      (Measure.pi (fun _ : Fin (k + 1) ↦ gaussianReal 0 1)).map (ringCyclicGaussianPathSample κ ρ k) := by
  let ℓ := k + 1
  let E := EuclideanSpace ℝ (Fin ℓ)
  let A := cyclicGaussianInnovationMatrix κ ρ W ℓ
  let L := rectangularEuclideanLinear A
  let T := quadraticRingInterpolatedPath ℓ (Real.sqrt (W / (ℓ : ℝ)))
  let e : (Fin ℓ → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin ℓ → ℝ)
  let ν := Measure.pi (fun _ : Fin ℓ ↦ gaussianReal 0 1)
  have hG : (stdGaussian E).map L = quadraticRingReferenceGaussian q W ℓ := by
    rw [map_stdGaussian_rectangularEuclideanLinear A,
      cyclicGaussianInnovationMatrix_covariance hκ hW hρ hd hb]
    rfl
  change (quadraticRingReferenceGaussian q W ℓ).map T = ν.map _
  rw [← hG, ← show ν.map e = stdGaussian E from map_pi_eq_stdGaussian,
    Measure.map_map L.continuous.measurable e.measurable,
    Measure.map_map T.continuous.measurable (L.continuous.measurable.comp e.measurable)]
  congr 1
  funext x
  ext t
  let y := (cyclicInnovationMatrix ρ ℓ)⁻¹ *ᵥ x
  have hL (i : Fin ℓ) : L (e x) i = (Real.sqrt (W * κ))⁻¹ * y i := by
    unfold L A cyclicGaussianInnovationMatrix
    rw [rectangularEuclideanLinear_apply, Matrix.smul_mulVec]
    rfl
  change T (L (e x)) t = (ringCyclicGaussianPathSample κ ρ k x) t
  rw [show T (L (e x)) t = _ from quadraticRingInterpolatedPath_apply _ _ _]
  simp only [hL, ringCyclicGaussianPathSample, ringIidGaussianPathSample, ContinuousMap.smul_apply,
    quadraticRingInterpolatedPath_apply, smul_eq_mul]
  have h : Real.sqrt (W / (ℓ : ℝ)) * (Real.sqrt (W * κ))⁻¹ =
      (Real.sqrt κ)⁻¹ * (Real.sqrt (ℓ : ℝ))⁻¹ := by
    rw [Real.sqrt_div hW.le, Real.sqrt_mul hW.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hW).ne']
  change Real.sqrt (W / (ℓ : ℝ)) * (∑ i, (Real.sqrt (W * κ))⁻¹ * y i *
      quadraticRingCenteredPrefixWeight ℓ (t : ℝ) i) =
    (Real.sqrt κ)⁻¹ * ((Real.sqrt (ℓ : ℝ))⁻¹ * ∑ i, y i * quadraticRingCenteredPrefixWeight ℓ (t : ℝ) i)
  simp_rw [mul_assoc (Real.sqrt (W * κ))⁻¹, ← Finset.mul_sum]
  rw [← mul_assoc, ← mul_assoc, h]

theorem ringCyclicGaussianVarianceScale_eq {q κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : |ρ| < 1) (hd : κ * (1 + ρ ^ 2) = (4 - 2 * q) / 9)
    (hb : κ * ρ = (2 * q - 1) / 9) :
    (Real.sqrt κ)⁻¹ / (1 - ρ) = (Real.sqrt (2 * (1 - q) / 3))⁻¹ := by
  have hp : 0 < 1 - ρ := sub_pos.mpr ((le_abs_self ρ).trans_lt hρ)
  have he : κ * (1 - ρ) ^ 2 = 2 * (1 - q) / 3 := by linear_combination hd - 2 * hb
  rw [← he, Real.sqrt_mul hκ.le, Real.sqrt_sq hp.le, mul_inv, div_eq_mul_inv]

theorem norm_ringCyclicGaussianPathSample_sub_le {δ κ ρ : ℝ} (hδ : 0 < δ)
    (hκ : (1 : ℝ) / 9 ≤ κ) (hρ : |ρ| ≤ 1 - δ / 2)
    (k : ℕ) (x : Fin (k + 1) → ℝ) :
    ‖ringCyclicGaussianPathSample κ ρ k x -
      ((Real.sqrt κ)⁻¹ / (1 - ρ)) • ringIidGaussianPathSample k x‖ ≤
      (24 / δ ^ 2) * (‖x‖ / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  let ℓ := k + 1
  let b := (Real.sqrt (ℓ : ℝ))⁻¹
  let a := (Real.sqrt κ)⁻¹
  let A := cyclicInnovationMatrix ρ ℓ
  let y := A⁻¹ *ᵥ x
  let d (i : Fin ℓ) := y ((finRotate ℓ).symm i) - y i
  let F := quadraticRingInterpolatedPath ℓ b
  have hb : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hρ' : |ρ| < 1 := by linarith only [hδ, hρ]
  have hDen : 0 < 1 - ρ := sub_pos.mpr ((le_abs_self ρ).trans_lt hρ')
  have hDet := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_cyclicInnovationMatrix hρ' ℓ)
  have hAx : A *ᵥ y = x := by unfold y; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hDet, Matrix.one_mulVec]
  have hx : WithLp.toLp 2 x = (1 - ρ) • WithLp.toLp 2 y - ρ • WithLp.toLp 2 d := by
    ext i
    have he := congrFun hAx i
    rw [show (A *ᵥ y) i = _ from cyclicInnovationMatrix_mulVec ρ y i] at he
    change x i = (1 - ρ) * y i - ρ * d i
    unfold d
    linarith only [he]
  have hF : F (WithLp.toLp 2 x) =
      (1 - ρ) • F (WithLp.toLp 2 y) - ρ • F (WithLp.toLp 2 d) := by
    rw [hx, map_sub, map_smul, map_smul]
  have hEq : ringCyclicGaussianPathSample κ ρ k x -
      (a / (1 - ρ)) • ringIidGaussianPathSample k x =
        ((a / (1 - ρ)) * ρ) • F (WithLp.toLp 2 d) := by
    change a • F (WithLp.toLp 2 y) - (a / (1 - ρ)) • F (WithLp.toLp 2 x) = _
    rw [hF, smul_sub, smul_smul, div_mul_cancel₀ _ hDen.ne', smul_smul]
    abel
  have ha' : a ≤ 3 := by
    have hs : (1 : ℝ) / 3 ≤ Real.sqrt κ := by
      rw [← Real.sqrt_sq (by norm_num : 0 ≤ (1 : ℝ) / 3)]
      exact Real.sqrt_le_sqrt (by norm_num at hκ ⊢; exact hκ)
    simpa only [a, inv_div, div_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hs
  have hR : (1 - |ρ|)⁻¹ ≤ 2 / δ := by
    simpa only [inv_div] using inv_anti₀ (by positivity : 0 < δ / 2) (show δ / 2 ≤ 1 - |ρ| by linarith only [hρ])
  have hD : (1 - ρ)⁻¹ ≤ 2 / δ :=
    (inv_anti₀ (sub_pos.mpr hρ') (sub_le_sub_left (le_abs_self ρ) 1)).trans hR
  have hY : ‖y‖ ≤ (2 / δ) * ‖x‖ := (norm_cyclicInnovationMatrix_inverse_mulVec_le hρ' x).trans
    ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_eq' (by rw [div_eq_mul_inv]) |>.trans_eq (mul_comm _ _))
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg ha, abs_of_pos hDen]
  have hMax : a / (1 - ρ) * |ρ| ≤ (3 : ℝ) * (2 / δ) := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul ha' hD (inv_nonneg.mpr hDen.le) (by norm_num : (0 : ℝ) ≤ 3)
    exact (mul_le_mul h hρ'.le (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hPath : ‖F (WithLp.toLp 2 d)‖ ≤ 2 * b * ‖y‖ :=
    norm_quadraticRingInterpolatedPath_rotate_sub_le k hb y
  calc
    _ ≤ (3 * (2 / δ)) * (2 * b * ((2 / δ) * ‖x‖)) :=
      mul_le_mul hMax (hPath.trans (mul_le_mul_of_nonneg_left hY (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by unfold b ℓ; ring

end NHBandPoisson
