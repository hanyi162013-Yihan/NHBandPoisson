module

public import NHBandPoisson.OpenKernelClippedHomogeneousLogRatio
public import NHBandPoisson.OpenPathGaussianLargeCoordinates

/-! When passing from a wider cube to coordinatewise clipping, the
local energy difference charges only the increments that were clipped. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

private theorem abs_sub_openPathClipCoordinate_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |x - openPathClipCoordinate T x| ≤ |x| := by
  rcases le_total x (-T) with h | h
  · have hx : x ≤ T := h.trans (neg_le_self hT)
    rw [openPathClipCoordinate, min_eq_right hx, max_eq_left h,
      abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (h.trans (neg_nonpos.mpr hT))]
    linarith only [hT]
  · rcases le_total x T with hx | hx
    · rw [openPathClipCoordinate_eq (abs_le.mpr ⟨h, hx⟩), sub_self, abs_zero]
      exact abs_nonneg _
    · rw [openPathClipCoordinate, min_eq_left hx, max_eq_right (neg_le_self hT),
        abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (hT.trans hx)]
      linarith only [hT]

theorem exists_abs_openKernelClippedHomogeneousLogRatio_sub_le_of_largeCoordinates {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 100 ≤ k → ∀ z : ℂ, ‖z‖ ^ 2 ≤ 21 / 50 →
      let W : ℝ := (k + 2 : ℕ)
      let s := Real.sqrt W
      s * |‖z‖ ^ 2 - 2 / 5| ≤ B → ∀ {T V : ℝ}, 1 ≤ T → T ≤ V → V ≤ s →
      ∀ x ∈ openPathIncrementCube n V,
        |openKernelClippedHomogeneousLogRatio k z V x -
          openKernelClippedHomogeneousLogRatio k z T x| ≤
          C * (V / s) * openPathLargeCoordinateSquareSum T x := by
  obtain ⟨C, hC, hRem⟩ := exists_openPathCompensatedRemainder_sub_le_of_changedCoordinates
  obtain ⟨D, hD, hSpec⟩ := exists_abs_openPathCompensatedEnergy_homogeneous_sub_lipschitz
  refine ⟨C + D * B + 255016, by positivity, ?_⟩
  intro n k hk z hz W s hRad T V hT hTV hVs x hx
  let q := ‖z‖ ^ 2
  let r : ℝ := 2 / 5
  let δ := |q - r|
  let R := V / s
  let P (i : Fin (n + 1)) := openPathClipCoordinate T (x i)
  let a (i : Fin (n + 1)) := s⁻¹ * x i
  let b (i : Fin (n + 1)) := s⁻¹ * P i
  let H := openKernelHomogeneousLogPrefactor (n := n) k z
  let E (y : Fin (n + 1) → ℝ) := openPathCompensatedEnergy q q y - openPathCompensatedEnergy r r y
  let A := openPathLargeCoordinateSquareSum T x
  have hW : 0 < W := by unfold W; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hV : 1 ≤ V := hT.trans hTV
  have hR : R ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (zero_le_one.trans hV) hs.le, (div_le_one hs).mpr hVs⟩
  have hA (i : Fin (n + 1)) : |a i| = s⁻¹ * |x i| := by
    unfold a
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have ha (i : Fin (n + 1)) : |a i| ≤ R := by
    rw [hA, show R = s⁻¹ * V by unfold R; ring]
    exact mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i) (inv_nonneg.mpr hs.le)
  have hb (i : Fin (n + 1)) : |b i| ≤ |a i| := by
    rw [hA, show |b i| = s⁻¹ * min |x i| T by
      unfold b P
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_openPathClipCoordinate hT₀]]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hs.le)
  have hD' (i : Fin (n + 1)) : |a i - b i| = s⁻¹ * |x i - P i| := by
    unfold a b
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have hd (i : Fin (n + 1)) : |a i - b i| ≤ |a i| := by
    rw [hD', hA]
    exact mul_le_mul_of_nonneg_left (abs_sub_openPathClipCoordinate_le hT₀ (x i)) (inv_nonneg.mpr hs.le)
  have hSmall (i : Fin (n + 1)) : T / s < |a i| ↔ T < |x i| := by
    rw [hA, div_eq_inv_mul]
    exact mul_lt_mul_iff_right₀ (inv_pos.mpr hs)
  have he (i : Fin (n + 1)) (hi : |a i| ≤ T / s) : a i = b i := by
    have hi' : |x i| ≤ T := le_of_not_gt (fun h ↦ (not_lt_of_ge hi) ((hSmall i).mpr h))
    exact congrArg (s⁻¹ * ·) (openPathClipCoordinate_eq hi').symm
  have hSquare : (∑ i, if T / s < |a i| then a i ^ 2 else 0) = (s⁻¹) ^ 2 * A := by
    unfold A openPathLargeCoordinateSquareSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : T < |x i|
    · simpa only [hSmall i, hi, ite_true, a] using mul_pow s⁻¹ (x i) 2
    · simp only [hSmall i, hi, ite_false, mul_zero]
  have hSum : (∑ i, |a i - b i|) ≤ s⁻¹ * A := by
    unfold A openPathLargeCoordinateSquareSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : T < |x i|
    · rw [ite_eq_left hi, hD']
      refine mul_le_mul_of_nonneg_left ((abs_sub_openPathClipCoordinate_le hT₀ (x i)).trans ?_)
        (inv_nonneg.mpr hs.le)
      rw [← sq_abs (x i)]
      exact le_self_pow₀ (hT.trans hi.le) (by norm_num)
    · simp only [hi, ite_false, mul_zero]
      have hEq := he i (le_of_not_gt (mt (hSmall i).mp hi))
      rw [hEq, sub_self, abs_zero]
  have hA₀ : 0 ≤ A := by
    unfold A openPathLargeCoordinateSquareSum
    exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  have hRem' := hRem r r R (T / s) (by norm_num [r]) (by norm_num [r]) hR (div_nonneg hT₀ hs.le) a b ha hb hd he
  rw [hSquare] at hRem'
  have hSpec' := hSpec q r hR a b ha (fun i ↦ (hb i).trans (ha i))
  have hH := abs_openKernelHomogeneousLogPrefactor_sub_le hk z hz a b
    (fun i ↦ (ha i).trans hR.2) (fun i ↦ (hb i).trans ((ha i).trans hR.2))
  let K := Real.log (kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ)
    (openKernelClippedAngularRate 0))
  have hVeq : openKernelClippedHomogeneousLogRatio k z V x =
      -W * openPathCompensatedRemainder r r a - W * E a + H a - K := by
    have h := openKernelClippedHomogeneousLogRatio_eq_energy_logPrefactor (k := k) z V x
    simpa only [a, openPathClipCoordinate_eq (mem_openPathIncrementCube.mp hx _)] using h
  have hTeq : openKernelClippedHomogeneousLogRatio k z T x =
      -W * openPathCompensatedRemainder r r b - W * E b + H b - K :=
    openKernelClippedHomogeneousLogRatio_eq_energy_logPrefactor z T x
  rw [hVeq, hTeq]
  rw [show (-W * openPathCompensatedRemainder r r a - W * E a + H a - K) -
    (-W * openPathCompensatedRemainder r r b - W * E b + H b - K) =
    -W * (openPathCompensatedRemainder r r a - openPathCompensatedRemainder r r b) +
      (-W * (E a - E b)) + (H a - H b) by ring]
  have hScale : W * s⁻¹ ^ 2 = 1 := by
    rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
    field_simp [hs.ne']
  have hScale' : W * s⁻¹ = s := by
    rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
    field_simp [hs.ne']
  have hRem'' : W * (C * R * (s⁻¹ ^ 2 * A)) = C * R * A := by
    calc
      _ = (W * s⁻¹ ^ 2) * (C * R * A) := by ring
      _ = _ := by rw [hScale, one_mul]
  have hSpec'' : W * (D * δ * R * (s⁻¹ * A)) ≤ D * B * R * A := by
    calc
      _ = (W * s⁻¹) * δ * (D * R * A) := by ring
      _ ≤ B * (D * R * A) := by rw [hScale']; exact mul_le_mul_of_nonneg_right hRad (by positivity)
      _ = _ := by ring
  have hH' : 255016 * (s⁻¹ * A) ≤ 255016 * R * A := by
    have h := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hs.le)
    rw [mul_one, ← div_eq_inv_mul] at h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hA₀)
      (by norm_num : 0 ≤ (255016 : ℝ))).trans_eq (by ring)
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hW]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRem' hW.le)
    (mul_le_mul_of_nonneg_left (hSpec'.trans (mul_le_mul_of_nonneg_left hSum (by positivity))) hW.le))
    (hH.trans (mul_le_mul_of_nonneg_left hSum (by norm_num)))).trans ?_
  exact (add_le_add (add_le_add hRem''.le hSpec'') hH').trans_eq (by change _ = (C + D * B + 255016) * R * A; ring)

end NHBandPoisson
