module

public import NHBandPoisson.RingGibbsLogRatioCubeLipschitz
public import NHBandPoisson.OpenPathSmoothClippedEnergyGradient
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The centered ring energy has a smooth clipping whose gradient is
controlled by a sum of local fourth powers. -/

@[expose] public noncomputable section

open scoped BigOperators InnerProductSpace

namespace NHBandPoisson

def ringSmoothClippedEnergyLogRatio {ℓ : ℕ} (q W T : ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  let y (i : Fin ℓ) := openPathSmoothScaledClip W T (x i)
  (-W) * (periodicEnergy q y - quadraticRingEnergy q y)

theorem contDiff_periodicEnergy (q : ℝ) (ℓ : ℕ) :
    ContDiff ℝ 1 (periodicEnergy (ℓ := ℓ) q) := by
  unfold periodicEnergy
  apply ContDiff.sum
  intro i _
  have h := (contDiff_openLocalRatioSlice 1 q zero_le_one).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hP (j : Fin ℓ) : ContDiff ℝ 1 (fun x : Fin ℓ → ℝ ↦ x j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) j).contDiff
  have h' := h.comp ((hP ((finRotate ℓ).symm i)).neg.prodMk (hP i))
  change ContDiff ℝ 1 (fun x : Fin ℓ → ℝ ↦ openLocalRatioSlice 1 q (-x ((finRotate ℓ).symm i), x i)) at h'
  simpa only [openLocalRatioSlice, openLocalRatioEnergy, localEnergy, neighborhoodRatio, one_mul] using h'

theorem contDiff_quadraticRingEnergy (q : ℝ) (ℓ : ℕ) :
    ContDiff ℝ 1 (quadraticRingEnergy (ℓ := ℓ) q) := by
  rw [show quadraticRingEnergy (ℓ := ℓ) q = _ from funext (quadraticRingEnergy_eq q)]
  fun_prop

theorem contDiff_ringSmoothClippedEnergyLogRatio (ℓ : ℕ) (q W T : ℝ) :
    ContDiff ℝ 1 (ringSmoothClippedEnergyLogRatio (ℓ := ℓ) q W T) := by
  let Y (x : EuclideanSpace ℝ (Fin ℓ)) (i : Fin ℓ) := openPathSmoothScaledClip W T (x i)
  have hY : ContDiff ℝ 1 Y := contDiff_pi.mpr fun i ↦
    (contDiff_openPathSmoothScaledClip W T).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  let R (x : Fin ℓ → ℝ) := periodicEnergy q x - quadraticRingEnergy q x
  have hR : ContDiff ℝ 1 R := (contDiff_periodicEnergy q ℓ).sub (contDiff_quadraticRingEnergy q ℓ)
  change ContDiff ℝ 1 (fun x ↦ (-W) • (R ∘ Y) x)
  exact (hR.comp hY).const_smul (-W)

private theorem deriv_openPathSmoothScaledClip_abs_le {W T : ℝ} (hW : 0 < W) (hT : 0 < T) (x : ℝ) :
    |deriv (openPathSmoothScaledClip W T) x| ≤ (Real.sqrt W)⁻¹ := by
  let s := Real.sqrt W
  have h := (((contDiff_openPathSmoothClipCoordinate T).differentiable (by norm_num) x).hasDerivAt.const_mul s⁻¹).deriv
  change deriv (openPathSmoothScaledClip W T) x = _ at h
  rw [h, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hW))]
  exact (mul_le_mul_of_nonneg_left (abs_deriv_openPathSmoothClipCoordinate_le hT x)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (mul_one _)

theorem fderiv_ringSmoothClippedEnergyLogRatio_apply {ℓ : ℕ} (q W T : ℝ)
    (x u : EuclideanSpace ℝ (Fin ℓ)) :
    let y (i : Fin ℓ) := openPathSmoothScaledClip W T (x i)
    fderiv ℝ (ringSmoothClippedEnergyLogRatio q W T) x u =
      ∑ i, (-W * (periodicScore q y i - flatScoreLinear q ℓ y i) *
        deriv (openPathSmoothScaledClip W T) (x i)) * u i := by
  intro y
  let E := EuclideanSpace ℝ (Fin ℓ)
  let S := openPathSmoothScaledClip W T
  let F := ringSmoothClippedEnergyLogRatio (ℓ := ℓ) q W T
  let R (v : Fin ℓ → ℝ) := -W * (periodicEnergy q v - quadraticRingEnergy q v)
  let v (i : Fin ℓ) := deriv S (x i) * u i
  have hR : ContDiff ℝ 1 R := by
    simpa only [R, smul_eq_mul] using
      ((contDiff_periodicEnergy q ℓ).sub (contDiff_quadraticRingEnergy q ℓ)).const_smul (-W)
  have hA (p d : E) : HasDerivAt (fun t : ℝ ↦ p + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add p
  have hB := ((contDiff_ringSmoothClippedEnergyLogRatio ℓ q W T).differentiable (by norm_num)
    (x + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 (hA x u)
  simp only [zero_smul, add_zero] at hB
  have hC : HasDerivAt (fun (t : ℝ) (i : Fin ℓ) ↦ S (x i + t * u i)) v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have h' := ((hasDerivAt_id' (0 : ℝ)).mul_const (u i)).const_add (x i)
    have hS := ((contDiff_openPathSmoothScaledClip W T).differentiable (by norm_num)
      (x i + (0 : ℝ) * u i)).hasDerivAt
    simpa only [id_eq, zero_mul, add_zero, one_mul, v, Function.comp_def] using hS.comp 0 h'
  have hC₀ : (fun i : Fin ℓ ↦ S (x i + (0 : ℝ) * u i)) = y := by funext i; simp [y, S]
  have hRD := (hR.differentiable (by norm_num) y).hasFDerivAt
  rw [← hC₀] at hRD
  have hD := hRD.comp_hasDerivAt 0 hC
  rw [hC₀] at hD
  have hE := ((periodicEnergy_firstDerivative q y v 0).sub
    (hasDerivAt_quadraticRingEnergy_along q y v 0)).const_mul (-W)
  simp only [zero_mul, add_zero, Pi.sub_apply] at hE
  have hAlong : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have hR' := (hR.differentiable (by norm_num) (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hAlong
  simp only [zero_smul, add_zero] at hR'
  have hValue : fderiv ℝ R y v = -W * ((∑ i, v i * periodicScore q y i) -
      (∑ i, v i * flatScoreLinear q ℓ y i)) := hR'.unique hE
  change (fderiv ℝ F x) u = _
  have he : (fderiv ℝ F x) u = (fderiv ℝ R y) v := hB.unique hD
  rw [he, hValue, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold v; ring

theorem exists_norm_fderiv_ringSmoothClippedEnergyLogRatio_sq_le :
    ∃ C > (0 : ℝ), ∀ {ℓ : ℕ} {q W T : ℝ}, 0 ≤ q → q ≤ 1 → 0 < W → 0 < T →
      2 * T ≤ Real.sqrt W → ∀ x : EuclideanSpace ℝ (Fin ℓ),
      ‖fderiv ℝ (ringSmoothClippedEnergyLogRatio q W T) x‖ ^ 2 ≤
        (C / W) * ∑ i, (min |x i| (2 * T)) ^ 4 := by
  obtain ⟨K, hK, hScore⟩ := exists_localScore_quadratic_error
  refine ⟨3 * K ^ 2, by positivity, ?_⟩
  intro ℓ q W T hq hq' hW hT hWT x
  let e := finRotate ℓ
  let s := Real.sqrt W
  let S := openPathSmoothScaledClip W T
  let y (i : Fin ℓ) := S (x i)
  let A (i : Fin ℓ) := min |x i| (2 * T)
  let M (i : Fin ℓ) := max (A (e.symm i)) (max (A i) (A (e i)))
  let c (i : Fin ℓ) := -W * (periodicScore q y i - flatScoreLinear q ℓ y i) * deriv S (x i)
  let h : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 c
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hs₂ : s ^ 2 = W := Real.sq_sqrt hW.le
  have hA (i : Fin ℓ) : 0 ≤ A i := le_min (abs_nonneg _) (by positivity)
  have hM (i : Fin ℓ) : 0 ≤ M i := (hA _).trans (le_max_left _ _)
  have hMs (i : Fin ℓ) : M i ≤ s := max_le ((min_le_right _ _).trans hWT)
    (max_le ((min_le_right _ _).trans hWT) ((min_le_right _ _).trans hWT))
  have hy (i : Fin ℓ) : |y i| ≤ s⁻¹ * A i := by
    unfold y S openPathSmoothScaledClip
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_left (abs_openPathSmoothClipCoordinate_le hT _) (inv_nonneg.mpr hs.le)
  have hC (i : Fin ℓ) : |c i| ≤ K * s⁻¹ * M i ^ 2 := by
    have hR : s⁻¹ * M i ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hMs i) (inv_nonneg.mpr hs.le)).trans_eq (inv_mul_cancel₀ hs.ne')
    have hLocal := hScore q (y (e.symm i)) (y i) (y (e i)) (s⁻¹ * M i)
      hq hq' (mul_nonneg (inv_nonneg.mpr hs.le) (hM i)) hR
      ((hy _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hs.le)))
      ((hy _).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (inv_nonneg.mpr hs.le)))
      ((hy _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (inv_nonneg.mpr hs.le)))
    unfold c
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hW, periodicScore, flatScoreLinear_apply]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hLocal hW.le)
      (deriv_openPathSmoothScaledClip_abs_le hW hT _) (abs_nonneg _) (by positivity)).trans_eq ?_
    change W * (K * (s⁻¹ * M i) ^ 2) * s⁻¹ = K * s⁻¹ * M i ^ 2
    rw [← hs₂]
    field_simp [hs.ne']
  have he : fderiv ℝ (ringSmoothClippedEnergyLogRatio q W T) x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ℓ))) h := by
    ext u
    rw [fderiv_ringSmoothClippedEnergyLogRatio_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, h, c, y, S, mul_comm]
  rw [he, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  have hCoord (i : Fin ℓ) : h i ^ 2 ≤ (K ^ 2 / W) *
      (A (e.symm i) ^ 4 + A i ^ 4 + A (e i) ^ 4) := by
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (hC i) 2
    rw [sq_abs] at hSq
    have hM4 : M i ^ 4 ≤ A (e.symm i) ^ 4 + A i ^ 4 + A (e i) ^ 4 := by
      unfold M
      rcases le_total (A (e.symm i)) (max (A i) (A (e i))) with h | h
      · rw [max_eq_right h]
        rcases le_total (A i) (A (e i)) with h' | h'
        · rw [max_eq_right h']; linarith only [pow_nonneg (hA (e.symm i)) 4, pow_nonneg (hA i) 4]
        · rw [max_eq_left h']; linarith only [pow_nonneg (hA (e.symm i)) 4, pow_nonneg (hA (e i)) 4]
      · rw [max_eq_left h]; linarith only [pow_nonneg (hA i) 4, pow_nonneg (hA (e i)) 4]
    change c i ^ 2 ≤ _
    refine hSq.trans ?_
    rw [show (K * s⁻¹ * M i ^ 2) ^ 2 = (K ^ 2 / W) * M i ^ 4 by
      rw [← hs₂]; field_simp [hs.ne']]
    exact mul_le_mul_of_nonneg_left hM4 (by positivity)
  refine (Finset.sum_le_sum fun i _ ↦ hCoord i).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp e (fun i ↦ A i ^ 4), Equiv.sum_comp e.symm (fun i ↦ A i ^ 4)]
  change (K ^ 2 / W) * (_ + _ + ∑ i, A i ^ 4) = (3 * K ^ 2 / W) * ∑ i, A i ^ 4
  ring

end NHBandPoisson
