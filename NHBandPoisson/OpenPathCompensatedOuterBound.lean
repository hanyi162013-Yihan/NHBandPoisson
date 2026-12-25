module

public import NHBandPoisson.OpenPathCompensatedLaplaceLimit
public import NHBandPoisson.OpenPathBoundaryInterpolatedPrecision

/-! Bounds on the two densities outside the common box of scaled increments. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

def openPathIncrementCube (n : ℕ) (R : ℝ) : Set (Fin (n + 1) → ℝ) :=
  Icc (fun _ ↦ -R) (fun _ ↦ R)

theorem mem_openPathIncrementCube {n : ℕ} {R : ℝ} {x : Fin (n + 1) → ℝ} :
    x ∈ openPathIncrementCube n R ↔ ∀ i, |x i| ≤ R := by
  constructor
  · intro hx i
    exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  · intro hx
    exact ⟨fun i ↦ (abs_le.mp (hx i)).1, fun i ↦ (abs_le.mp (hx i)).2⟩

theorem measurableSet_openPathIncrementCube (n : ℕ) (R : ℝ) :
    MeasurableSet (openPathIncrementCube n R) := measurableSet_Icc

def openPathIncrementBall (n : ℕ) (R : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∑ i, x i ^ 2) ≤ R ^ 2}

theorem openPathIncrementBall_subset_cube {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    openPathIncrementBall n R ⊆ openPathIncrementCube n R := by
  intro x hx
  apply mem_openPathIncrementCube.mpr
  intro i
  have h : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  rw [← sq_abs (x i)] at h
  exact le_of_sq_le_sq (h.trans hx) hR

theorem measurableSet_openPathIncrementBall (n : ℕ) (R : ℝ) :
    MeasurableSet (openPathIncrementBall n R) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem sq_le_scaled_huber_sum_of_not_mem_ball {n : ℕ} {R s : ℝ}
    (hR : 0 ≤ R) (hRs : R ≤ s) {x : Fin (n + 1) → ℝ} (hx : x ∉ openPathIncrementBall n R) :
    R ^ 2 ≤ ∑ i, min (x i ^ 2) (s * |x i|) := by
  have hs : 0 ≤ s := hR.trans hRs
  by_cases h : ∀ i, |x i| ≤ s
  · have he (i : Fin (n + 1)) : min (x i ^ 2) (s * |x i|) = x i ^ 2 := by
      rw [min_eq_left]
      rw [← sq_abs (x i), pow_two]
      exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
    simp_rw [he]
    exact le_of_not_ge hx
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hi' : R ≤ |x i| := hRs.trans (le_of_not_ge hi)
    have hPow := pow_le_pow_left₀ hR hi' 2
    rw [sq_abs] at hPow
    have hLin : R ^ 2 ≤ s * |x i| := by
      rw [pow_two]
      exact mul_le_mul hRs hi' hR hs
    exact (le_min hPow hLin).trans
      (Finset.single_le_sum (fun j _ ↦ le_min (sq_nonneg _) (mul_nonneg hs (abs_nonneg _)))
        (Finset.mem_univ i))

def openPathOuterLaplaceEnvelope {n : ℕ} (C R : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.exp (-(C / 2) * R ^ 2 + C * ((n + 1 : ℕ) : ℝ) / 8) *
    Real.exp (-((C / 4) * ∑ i, |x i|))

private theorem exp_le_openPathOuterLaplaceEnvelope {n : ℕ} {C R B a : ℝ} (hC : 0 ≤ C)
    (x : Fin (n + 1) → ℝ) (hB : (∑ i, min ((x i) ^ 2) |x i|) ≤ B) (hBR : R ^ 2 ≤ B)
    (ha : a ≤ -(C * B) + (C / 4) * ∑ i, |x i|) :
    Real.exp a ≤ openPathOuterLaplaceEnvelope C R x := by
  have hHuber := (sum_abs_sub_quarter_le_sum_huber x).trans hB
  have h₁ := mul_le_mul_of_nonneg_left hHuber (by positivity : 0 ≤ C / 2)
  have h₂ := mul_le_mul_of_nonneg_left hBR (by positivity : 0 ≤ C / 2)
  rw [openPathOuterLaplaceEnvelope, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [ha, h₁, h₂]

theorem scaledOpenPathCompensatedDensity_le_outerEnvelope_of_not_mem_ball {q r W L R : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (hW : 1 ≤ W) (hGap : L ≤ (openPathCoercivityConstant q / 4) * Real.sqrt W)
    (hR : 0 ≤ R) (hR' : R ≤ Real.sqrt W)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ} (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    {x : Fin (n + 1) → ℝ} (hx : x ∉ openPathIncrementBall n R) :
    scaledOpenPathCompensatedDensity q r W H x ≤ openPathOuterLaplaceEnvelope (openPathCoercivityConstant q) R x := by
  let C := openPathCoercivityConstant q
  let s := Real.sqrt W
  let y (i : Fin (n + 1)) := s⁻¹ * x i
  let B := ∑ i, min ((x i) ^ 2) (s * |x i|)
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  have hW' := zero_lt_one.trans_le hW
  have hs : 0 < s := Real.sqrt_pos.mpr hW'
  have hs₁ : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
  have hE := mul_le_mul_of_nonneg_left (openPathCompensatedEnergy_coercive hq hq'.le hr hr' y) hW'.le
  have hSum : W * (∑ i, min ((y i) ^ 2) |y i|) = B := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ scaled_huber_eq hW' (x i))
  have hE' : C * B ≤ W * openPathCompensatedEnergy q r y := by
    change W * (C * ∑ i, min ((y i) ^ 2) |y i|) ≤ _ at hE
    rwa [← mul_assoc, mul_comm W C, mul_assoc, hSum] at hE
  have hLip' : H y - H 0 ≤ (C / 4) * ∑ i, |x i| := by
    have h := (le_abs_self _).trans (hLip y)
    have hL : L * s⁻¹ ≤ C / 4 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hs).mpr hGap
    simp only [y, abs_mul, abs_of_pos (inv_pos.mpr hs), ← Finset.mul_sum] at h
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hB : (∑ i, min ((x i) ^ 2) |x i|) ≤ B :=
    Finset.sum_le_sum fun i _ ↦ min_le_min le_rfl (le_mul_of_one_le_left (abs_nonneg _) hs₁)
  have hBR : R ^ 2 ≤ B := sq_le_scaled_huber_sum_of_not_mem_ball hR hR' hx
  exact exp_le_openPathOuterLaplaceEnvelope hC.le x hB hBR (by linarith only [hLip', hE'])

theorem openPathFlatGaussianWeight_le_outerEnvelope_of_not_mem_ball {q R : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : x ∉ openPathIncrementBall n R) :
    openPathFlatGaussianWeight q x ≤ openPathOuterLaplaceEnvelope (openPathCoercivityConstant q) R x := by
  let C := openPathCoercivityConstant q
  let B := ∑ i, (x i) ^ 2
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  have hq₁ : q ≤ 1 := by linarith
  have hE := openPathFlatPrecision_quadratic_ge hq hq₁ n x
  have hEC : C * B ≤ (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2 := by
    have hB₀ : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    have h := mul_le_mul_of_nonneg_right (show C ≤ (1 - q) / 9 by
      unfold C openPathCoercivityConstant; linarith only [hq']) hB₀
    change 2 * (1 - q) / 9 * B ≤ _ at hE
    linarith only [h, hE]
  have hB : (∑ i, min ((x i) ^ 2) |x i|) ≤ B := Finset.sum_le_sum fun i _ ↦ min_le_left _ _
  have hBR : R ^ 2 ≤ B := le_of_not_ge hx
  have hLinear : 0 ≤ (C / 4) * ∑ i, |x i| := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact exp_le_openPathOuterLaplaceEnvelope hC.le x hB hBR (by linarith only [hEC, hLinear])

theorem scaledOpenPathCompensatedDensity_le_outerEnvelope {q r W L R : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (hW : 1 ≤ W) (hGap : L ≤ (openPathCoercivityConstant q / 4) * Real.sqrt W)
    (hR : 0 ≤ R) (hR' : R ≤ Real.sqrt W)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ} (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    {x : Fin (n + 1) → ℝ} (hx : x ∉ openPathIncrementCube n R) :
    scaledOpenPathCompensatedDensity q r W H x ≤ openPathOuterLaplaceEnvelope (openPathCoercivityConstant q) R x :=
  scaledOpenPathCompensatedDensity_le_outerEnvelope_of_not_mem_ball hq hq' hr hr' hW hGap hR hR' hLip
    (fun h ↦ hx (openPathIncrementBall_subset_cube hR h))

theorem openPathFlatGaussianWeight_le_outerEnvelope {q R : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hR : 0 ≤ R) {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : x ∉ openPathIncrementCube n R) :
    openPathFlatGaussianWeight q x ≤ openPathOuterLaplaceEnvelope (openPathCoercivityConstant q) R x :=
  openPathFlatGaussianWeight_le_outerEnvelope_of_not_mem_ball hq hq'
    (fun h ↦ hx (openPathIncrementBall_subset_cube hR h))

end NHBandPoisson
