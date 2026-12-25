module

public import NHBandPoisson.OpenPathCompensatedRemainderLipschitz
public import NHBandPoisson.OpenPathClippedCubicComparison

/-! A signed extension of the central log-density error whose mean and
fluctuations can be estimated separately. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openPathClipCoordinate (T x : ℝ) : ℝ := max (-T) (min T x)

theorem openPathClipCoordinate_eq {T x : ℝ} (hx : |x| ≤ T) : openPathClipCoordinate T x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  rw [openPathClipCoordinate, min_eq_right h₂, max_eq_right h₁]

theorem abs_openPathClipCoordinate {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |openPathClipCoordinate T x| = min |x| T := by
  rcases le_total x (-T) with h | h
  · have hx : x ≤ T := h.trans (neg_le_self hT)
    rw [openPathClipCoordinate, min_eq_right hx, max_eq_left h, abs_neg, abs_of_nonneg hT,
      min_eq_right (le_abs.mpr (Or.inr (by linarith only [h])))]
  · rcases le_total x T with hx | hx
    · have h' := abs_le.mpr ⟨h, hx⟩
      rw [openPathClipCoordinate_eq h', min_eq_left h']
    · rw [openPathClipCoordinate, min_eq_left hx, max_eq_right (neg_le_self hT), abs_of_nonneg hT,
        min_eq_right (hx.trans (le_abs_self x))]

theorem abs_openPathClipCoordinate_sub_le (T x y : ℝ) :
    |openPathClipCoordinate T x - openPathClipCoordinate T y| ≤ |x - y| := by
  unfold openPathClipCoordinate
  have h := abs_max_sub_max_le_max (-T) (min T x) (-T) (min T y)
  have h' := abs_min_sub_min_le_max T x T y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min T x - min T y))] at h
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h'
  exact h.trans h'

def openPathClippedSignedLogError {n : ℕ} (q r W T : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * openPathClipCoordinate T (x i)
  (-W) * openPathCompensatedRemainder q r y + (H y - H 0)

theorem measurable_openPathClippedSignedLogError {n : ℕ} (q r W T : ℝ)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    Measurable (openPathClippedSignedLogError q r W T H) := by
  unfold openPathClippedSignedLogError
  let S (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * openPathClipCoordinate T (x i)
  have hS : Measurable S := .of_eval fun i ↦ by unfold S openPathClipCoordinate; fun_prop
  have hQ : Measurable (fun y : Fin (n + 1) → ℝ ↦ (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2) := by
    unfold dotProduct Matrix.mulVec dotProduct
    fun_prop
  have hR : Measurable (openPathCompensatedRemainder (n := n) q r) :=
    (measurable_openPathCompensatedEnergy q r n).sub hQ
  exact ((hR.comp hS).const_mul _).add ((hH.comp hS).sub_const _)

theorem scaledOpenPathCompensatedDensity_eq_exp_signedLogError_mul_gaussian {n : ℕ}
    {q r W T : ℝ} (hW : 0 < W) {H : (Fin (n + 1) → ℝ) → ℝ}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n T) :
    scaledOpenPathCompensatedDensity q r W H x =
      Real.exp (openPathClippedSignedLogError q r W T H x) * openPathFlatGaussianWeight q x := by
  let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
  have he (i : Fin (n + 1)) : openPathClipCoordinate T (x i) = x i :=
    openPathClipCoordinate_eq (mem_openPathIncrementCube.mp hx i)
  unfold scaledOpenPathCompensatedDensity openPathClippedSignedLogError openPathFlatGaussianWeight
  simp only [he, ← Real.exp_add]
  apply congrArg Real.exp
  have h := width_mul_openFlatQuadraticForm_scale hW q n x
  change W * (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) = _ at h
  change -W * openPathCompensatedEnergy q r y + (H y - H 0) =
    -W * openPathCompensatedRemainder q r y + (H y - H 0) +
      -(x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2
  unfold openPathCompensatedRemainder
  rw [← h]
  ring

theorem exists_abs_openPathClippedSignedLogError_sub_le :
    ∃ C > (0 : ℝ), ∀ {q r W T L : ℝ}, q ∈ Icc 0 1 → r ∈ Icc 0 1 → 0 < W → 0 ≤ T →
      T / Real.sqrt W ≤ 1 → 0 ≤ L → ∀ {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ},
      (∀ x y, |H x - H y| ≤ L * ∑ i, |x i - y i|) →
      ∀ x y, |openPathClippedSignedLogError q r W T H x - openPathClippedSignedLogError q r W T H y| ≤
        ((C * T ^ 2 + L) / Real.sqrt W) * ∑ i, |x i - y i| := by
  obtain ⟨C, hC, hRem⟩ := exists_openPathCompensatedRemainder_lipschitz
  refine ⟨C, hC, ?_⟩
  intro q r W T L hq hr hW hT hT' hL n H hH x y
  let s := Real.sqrt W
  let P (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := s⁻¹ * openPathClipCoordinate T (z i)
  let R := T / s
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hR : R ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hT hs.le, hT'⟩
  have hP (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : |P z i| ≤ R := by
    unfold P R
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_openPathClipCoordinate hT, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hs.le)
  have hD : (∑ i, |P x i - P y i|) ≤ s⁻¹ * ∑ i, |x i - y i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold P
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_left (abs_openPathClipCoordinate_sub_le T (x i) (y i)) (inv_nonneg.mpr hs.le)
  have h := abs_add_le (-W * (openPathCompensatedRemainder q r (P x) - openPathCompensatedRemainder q r (P y)))
    (H (P x) - H (P y))
  have hE : openPathClippedSignedLogError q r W T H x - openPathClippedSignedLogError q r W T H y =
      -W * (openPathCompensatedRemainder q r (P x) - openPathCompensatedRemainder q r (P y)) +
        (H (P x) - H (P y)) := by
    unfold openPathClippedSignedLogError P s
    ring
  rw [abs_mul, abs_neg, abs_of_pos hW] at h
  rw [hE]
  calc
    _ ≤ W * (C * R ^ 2 * ∑ i, |P x i - P y i|) + L * ∑ i, |P x i - P y i| :=
      h.trans (add_le_add (mul_le_mul_of_nonneg_left (hRem q r R hq hr hR _ _ (hP x) (hP y)) hW.le)
        (hH _ _))
    _ = (W * C * R ^ 2 + L) * ∑ i, |P x i - P y i| := by ring
    _ ≤ (W * C * R ^ 2 + L) * (s⁻¹ * ∑ i, |x i - y i|) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by
      change (W * C * (T / s) ^ 2 + L) * (s⁻¹ * ∑ i, |x i - y i|) =
        ((C * T ^ 2 + L) / s) * ∑ i, |x i - y i|
      rw [div_pow, Real.sq_sqrt hW.le]
      field_simp [hW.ne', hs.ne']

theorem abs_openPathClippedSignedLogError_le_clippedCubicEnvelope {n : ℕ} {q r W T A L : ℝ}
    (hW : 0 < W) (hT : 0 ≤ T) {H : (Fin (n + 1) → ℝ) → ℝ}
    (hH : ∀ x, |H x - H 0| ≤ L * ∑ i, |x i|)
    (hCubic : ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ T / Real.sqrt W) →
      |openPathCompensatedRemainder q r y| ≤ A * ∑ i, |y i| ^ 3) (x : Fin (n + 1) → ℝ) :
    |openPathClippedSignedLogError q r W T H x| ≤ openPathClippedCubicEnvelope A L (Real.sqrt W) T x := by
  let s := Real.sqrt W
  let y (i : Fin (n + 1)) := s⁻¹ * openPathClipCoordinate T (x i)
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hAbs (i : Fin (n + 1)) : |y i| = s⁻¹ * min |x i| T := by
    unfold y
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_openPathClipCoordinate hT]
  have hy (i : Fin (n + 1)) : |y i| ≤ T / s := by
    rw [hAbs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hs.le)
  have hS : W * (s⁻¹) ^ 3 = s⁻¹ := by
    rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
    field_simp [hs.ne']
  have h := (abs_add_le (-W * openPathCompensatedRemainder q r y) (H y - H 0))
  rw [abs_mul, abs_neg, abs_of_pos hW] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (hCubic y hy) hW.le) (hH y)).trans_eq ?_)
  simp only [hAbs, mul_pow, ← Finset.mul_sum, openPathClippedCubicEnvelope]
  change W * (A * ((s⁻¹) ^ 3 * ∑ i, (min |x i| T) ^ 3)) + L * (s⁻¹ * ∑ i, min |x i| T) = _
  rw [show W * (A * ((s⁻¹) ^ 3 * ∑ i, (min |x i| T) ^ 3)) =
      (W * (s⁻¹) ^ 3) * A * ∑ i, (min |x i| T) ^ 3 by ring, hS]
  unfold s
  ring

end NHBandPoisson
