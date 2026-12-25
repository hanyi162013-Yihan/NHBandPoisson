module

public import NHBandPoisson.OpenPathAdjacentPotentialGradient
public import NHBandPoisson.OpenPathBulkPrecisionCorrection
public import NHBandPoisson.OpenPathSmoothClipCoordinate

/-! The smooth clipped energy ratio has squared gradient bounded by
the sum of the clipped fourth powers, divided by the width. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openPathSmoothScaledClip (W T x : ℝ) : ℝ :=
  (Real.sqrt W)⁻¹ * openPathSmoothClipCoordinate T x

def openPathSmoothClippedEnergyLogRatio {n : ℕ} (q r W T : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  -W * openPathAdjacentPotential
    (quadraticTaylorRemainder (openLocalRatioSlice 0 q))
    (fun p ↦ quadraticTaylorRemainder (openLocalRatioSlice 1 q) p + (q - r) * openPathBulkPrecisionCorrection p)
    (quadraticTaylorRemainder (openLocalRatioSlice 0 q))
    (openPathSmoothScaledClip W T) x

theorem openPathSmoothClippedEnergyLogRatio_eq {n : ℕ} (q r W T : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    let y (i : Fin (n + 1)) := openPathSmoothScaledClip W T (x i)
    openPathSmoothClippedEnergyLogRatio q r W T x =
      -W * (openPathCompensatedEnergy q q y - (y ⬝ᵥ (openPathFlatPrecision r n *ᵥ y)) / 2) := by
  intro y
  have h := openPathCompensatedRemainder_eq_sum q q y
  have hQ := openPathFlatPrecision_half_quadratic_sub_eq q r y
  unfold openPathCompensatedRemainder at h
  unfold openPathSmoothClippedEnergyLogRatio openPathAdjacentPotential
  change -W * (quadraticTaylorRemainder (openLocalRatioSlice 0 q) (y 0, 0) +
    (∑ i : Fin n, (quadraticTaylorRemainder (openLocalRatioSlice 1 q) (-y i.castSucc, y i.succ) +
      (q - r) * openPathBulkPrecisionCorrection (-y i.castSucc, y i.succ))) +
    quadraticTaylorRemainder (openLocalRatioSlice 0 q) (-y (Fin.last n), 0)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination W * h + W * hQ

theorem contDiff_openPathSmoothScaledClip (W T : ℝ) : ContDiff ℝ 1 (openPathSmoothScaledClip W T) := by
  exact (contDiff_openPathSmoothClipCoordinate T).const_smul (Real.sqrt W)⁻¹

theorem contDiff_openPathSmoothClippedEnergyLogRatio (n : ℕ) (q r W T : ℝ) :
    ContDiff ℝ 1 (openPathSmoothClippedEnergyLogRatio (n := n) q r W T) := by
  unfold openPathSmoothClippedEnergyLogRatio
  have h₀ : ContDiff ℝ 1 (quadraticTaylorRemainder (openLocalRatioSlice 0 q)) :=
    contDiff_quadraticTaylorRemainder ((contDiff_openLocalRatioSlice 0 q le_rfl).of_le (by norm_num))
  have h₁ : ContDiff ℝ 1 (quadraticTaylorRemainder (openLocalRatioSlice 1 q)) :=
    contDiff_quadraticTaylorRemainder ((contDiff_openLocalRatioSlice 1 q zero_le_one).of_le (by norm_num))
  exact (contDiff_openPathAdjacentPotential h₀
    (h₁.add (contDiff_openPathBulkPrecisionCorrection.const_smul (q - r))) h₀
    (contDiff_openPathSmoothScaledClip W T)).const_smul (-W)

theorem exists_norm_fderiv_openPathSmoothClippedEnergyLogRatio_sq_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {q r W T : ℝ}, q ∈ Icc 0 1 → 0 < W → 0 < T →
      2 * T ≤ Real.sqrt W → Real.sqrt W * |q - r| ≤ B →
      ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        ‖fderiv ℝ (openPathSmoothClippedEnergyLogRatio q r W T) x‖ ^ 2 ≤
          (K / W) * (((n + 1 : ℕ) : ℝ) + ∑ i, (min |x i| (2 * T)) ^ 4) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_openLocalRatioSlice_deriv_bound 0 le_rfl
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_openLocalRatioSlice_deriv_bound 1 zero_le_one
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  let D := C + 2 * B
  have hD : 0 < D := by unfold D; positivity
  refine ⟨72 * D ^ 2, by positivity, ?_⟩
  intro n q r W T hq hW hT hTs hRad x
  let s := Real.sqrt W
  let S := openPathSmoothScaledClip W T
  let M (u : ℝ) := min |u| (2 * T)
  let A (u : ℝ) := (D / W) * (1 + M u ^ 2)
  let L := quadraticTaylorRemainder (openLocalRatioSlice 0 q)
  let I (p : ℝ × ℝ) := quadraticTaylorRemainder (openLocalRatioSlice 1 q) p +
    (q - r) * openPathBulkPrecisionCorrection p
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hs₂ : s ^ 2 = W := Real.sq_sqrt hW.le
  have hM (u : ℝ) : 0 ≤ M u := le_min (abs_nonneg _) (by positivity)
  have hS (u : ℝ) : |S u| ≤ s⁻¹ * M u := by
    unfold S openPathSmoothScaledClip
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_left (abs_openPathSmoothClipCoordinate_le hT u) (inv_nonneg.mpr hs.le)
  have hS₁ (u : ℝ) : |S u| ≤ 1 := by
    refine (hS u).trans ((mul_le_mul_of_nonneg_left ((min_le_right |u| (2 * T)).trans hTs)
      (inv_nonneg.mpr hs.le)).trans_eq ?_)
    exact inv_mul_cancel₀ hs.ne'
  have hSc (u : ℝ) : |deriv S u| ≤ s⁻¹ := by
    have h := (((contDiff_openPathSmoothClipCoordinate T).differentiable (by norm_num) u).hasDerivAt.const_mul s⁻¹).deriv
    change deriv S u = _ at h
    rw [h, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left (abs_deriv_openPathSmoothClipCoordinate_le hT u)
      (inv_nonneg.mpr hs.le)).trans_eq (mul_one _)
  have hA (u : ℝ) : 0 ≤ A u := by unfold A; positivity
  have hL : ContDiff ℝ 1 L := contDiff_quadraticTaylorRemainder
    ((contDiff_openLocalRatioSlice 0 q le_rfl).of_le (by norm_num))
  have hI : ContDiff ℝ 1 I := (contDiff_quadraticTaylorRemainder
    ((contDiff_openLocalRatioSlice 1 q zero_le_one).of_le (by norm_num))).add
      (contDiff_openPathBulkPrecisionCorrection.const_smul (q - r))
  have hR₀ {p : ℝ × ℝ} (hp : ‖p‖ ≤ 1) : ‖fderiv ℝ L p‖ ≤ C * ‖p‖ ^ 2 :=
    (norm_fderiv_quadraticTaylorRemainder_le (contDiff_openLocalRatioSlice 0 q le_rfl)
      (norm_nonneg _) hC₀.le (fun z hz ↦ hb₀ q hq z (hz.trans hp)) le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hR₁ {p : ℝ × ℝ} (hp : ‖p‖ ≤ 1) : ‖fderiv ℝ I p‖ ≤ C * ‖p‖ ^ 2 + 2 * |q - r| * ‖p‖ := by
    have h := norm_fderiv_quadraticTaylorRemainder_le (contDiff_openLocalRatioSlice 1 q zero_le_one)
      (norm_nonneg p) hC₁.le (fun z hz ↦ hb₁ q hq z (hz.trans hp)) le_rfl
    let F := quadraticTaylorRemainder (openLocalRatioSlice 1 q)
    let G (p : ℝ × ℝ) := (q - r) * openPathBulkPrecisionCorrection p
    have hF : DifferentiableAt ℝ F p := (contDiff_quadraticTaylorRemainder
      ((contDiff_openLocalRatioSlice 1 q zero_le_one).of_le (by norm_num))).differentiable (by norm_num) p
    have hG : HasFDerivAt G ((q - r) • fderiv ℝ openPathBulkPrecisionCorrection p) p :=
      (contDiff_openPathBulkPrecisionCorrection.differentiable (by norm_num) p).hasFDerivAt.const_smul (q - r)
    change ‖fderiv ℝ (F + G) p‖ ≤ _
    rw [fderiv_add hF hG.differentiableAt, hG.fderiv]
    refine (norm_add_le _ _).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_fderiv_openPathBulkPrecisionCorrection_le p) (abs_nonneg _)).trans_eq (by ring)
  have hInv : (s⁻¹) ^ 2 = W⁻¹ := by rw [inv_pow, hs₂]
  have hδ : |q - r| ≤ B / s := (le_div_iff₀ hs).mpr ((mul_comm _ _).le.trans hRad)
  have hEnd (u : ℝ) (v : ℝ) (hv : |v| = |S u|) : ‖fderiv ℝ L (v, 0)‖ ≤ A u := by
    have hN : ‖(v, (0 : ℝ))‖ = |S u| := by simp [Prod.norm_def, Real.norm_eq_abs, hv]
    refine (hR₀ (by rw [hN]; exact hS₁ u)).trans ?_
    rw [hN]
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (hS u) 2
    rw [mul_pow, hInv] at hSq
    calc
      _ ≤ C * (W⁻¹ * M u ^ 2) := mul_le_mul_of_nonneg_left hSq hC.le
      _ ≤ A u := by
        have hCD : C ≤ D := by unfold D; linarith only [hB]
        unfold A
        have hW' := inv_nonneg.mpr hW.le
        rw [div_eq_mul_inv]
        nlinarith only [mul_le_mul_of_nonneg_right hCD (mul_nonneg hW' (sq_nonneg (M u))),
          mul_nonneg hD.le hW']
  have hMid (u v : ℝ) : ‖fderiv ℝ I (-S u, S v)‖ ≤ A u + A v := by
    let p := (-S u, S v)
    have hN : ‖p‖ = max |S u| |S v| := by simp [p, Prod.norm_def, Real.norm_eq_abs]
    have hp : ‖p‖ ≤ 1 := hN.trans_le (max_le (hS₁ u) (hS₁ v))
    have hP : ‖p‖ ≤ s⁻¹ * (M u + M v) := by
      rw [hN, mul_add]
      exact max_le ((hS u).trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hs.le) (hM v))))
        ((hS v).trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hs.le) (hM u))))
    have hpSq : ‖p‖ ^ 2 ≤ W⁻¹ * (M u ^ 2 + M v ^ 2) := by
      rw [hN]
      rcases le_total |S u| |S v| with h | h
      · rw [max_eq_right h]
        have h' := pow_le_pow_left₀ (abs_nonneg _) (hS v) 2
        rw [mul_pow, hInv] at h'
        exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (inv_nonneg.mpr hW.le))
      · rw [max_eq_left h]
        have h' := pow_le_pow_left₀ (abs_nonneg _) (hS u) 2
        rw [mul_pow, hInv] at h'
        exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (inv_nonneg.mpr hW.le))
    have hδP : 2 * |q - r| * ‖p‖ ≤ 2 * B * W⁻¹ * (M u + M v) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hδ (by norm_num)) hP (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [div_eq_mul_inv, ← hInv]
      ring
    refine (hR₁ hp).trans ((add_le_add (mul_le_mul_of_nonneg_left hpSq hC.le) hδP).trans ?_)
    have h := mul_le_mul_of_nonneg_left (show M u + M v ≤ (1 + M u ^ 2) + (1 + M v ^ 2) by
      nlinarith only [sq_nonneg (M u - 1 / 2), sq_nonneg (M v - 1 / 2)])
      (mul_nonneg (by positivity : 0 ≤ 2 * B) (inv_nonneg.mpr hW.le))
    unfold A D
    simp only [div_eq_mul_inv]
    nlinarith only [h, mul_nonneg hC.le (inv_nonneg.mpr hW.le)]
  have hGrad := norm_fderiv_openPathAdjacentPotential_le hL hI hL (contDiff_openPathSmoothScaledClip W T)
    (inv_nonneg.mpr hs.le) hSc hA (fun u ↦ hEnd u (S u) rfl) hMid
    (fun u ↦ hEnd u (-S u) (abs_neg _)) x
  let F := openPathAdjacentPotential (n := n) L I L S
  have hFD := ((contDiff_openPathAdjacentPotential hL hI hL (contDiff_openPathSmoothScaledClip W T)).differentiable
    (by norm_num) x).hasFDerivAt.const_smul (-W)
  change HasFDerivAt (openPathSmoothClippedEnergyLogRatio q r W T) ((-W) • fderiv ℝ F x) x at hFD
  rw [hFD.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hW]
  have hStep := pow_le_pow_left₀ (mul_nonneg hW.le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hGrad hW.le) 2
  refine hStep.trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  have hAS : ∑ i, A (x i) ^ 2 = (D / W) ^ 2 * ∑ i, (1 + M (x i) ^ 2) ^ 2 := by
    unfold A
    simp_rw [mul_pow, Finset.mul_sum]
  rw [hAS, mul_pow, hInv]
  have hSum : (∑ i, (1 + M (x i) ^ 2) ^ 2) ≤
      2 * (((n + 1 : ℕ) : ℝ) + ∑ i, M (x i) ^ 4) := by
    calc
      _ ≤ ∑ i, 2 * (1 + M (x i) ^ 4) := Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [sq_nonneg (1 - M (x i) ^ 2)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
  let D' := W ^ 2 * (6 ^ 2 * W⁻¹) * (D / W) ^ 2
  have hD' : 0 ≤ D' := by unfold D'; positivity
  calc
    _ = D' * (∑ i, (1 + M (x i) ^ 2) ^ 2) := by unfold D'; ring
    _ ≤ D' * (2 * (((n + 1 : ℕ) : ℝ) + ∑ i, M (x i) ^ 4) ) :=
      mul_le_mul_of_nonneg_left hSum hD'
    _ = _ := by unfold D' M; field_simp [hW.ne']; ring

end NHBandPoisson
