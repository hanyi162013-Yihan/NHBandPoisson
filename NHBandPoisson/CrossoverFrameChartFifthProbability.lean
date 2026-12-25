module

public import NHBandPoisson.CrossoverFrameChartUniformTaylor
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A uniform fifth-moment bound makes the total fifth-order Taylor
remainder negligible at the critical width scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates (k + 1)

def crossoverCyclicFrameTaylorError {I : Type*} [Fintype I] (q : ℝ)
    (next : Equiv.Perm I) (x : I → X) (t : ℝ) : ℝ :=
  (∑ i, ginibreFramePairAction q (t • x i, t • x (next i))) -
    ∑ i, crossoverFrameChartTaylorValue q (x (next i)) (x i) t

set_option maxHeartbeats 10000000 in
theorem tendsto_measureReal_crossoverCyclicFrameTaylorError
    (L : ℕ → ℕ) (W q : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (hQ : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1)
    (next : ∀ n, Equiv.Perm (Fin (L n)))
    (ν : ∀ n, ProbabilityMeasure (Fin (L n) → X))
    {A B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hAspect : ∀ᶠ n in atTop, (L n : ℝ) ≤ A * W n)
    (hMom : ∀ᶠ n in atTop, ∀ i : Fin (L n),
      Integrable (fun x : Fin (L n) → X ↦ ‖(x i, x (next n i))‖ ^ 5) (ν n : Measure _) ∧
        (∫ x : Fin (L n) → X, ‖(x i, x (next n i))‖ ^ 5 ∂(ν n : Measure _)) ≤ B) :
    Tendsto (fun n ↦ (ν n : Measure (Fin (L n) → X)).real {x |
      ε < W n * |crossoverCyclicFrameTaylorError (q n) (next n) x (Real.sqrt (W n))⁻¹|})
      atTop (𝓝 0) := by
  obtain ⟨r, hr, C, hC, hBound⟩ := exists_crossoverCyclicFramePairAction_uniform_fifth (k := k)
  let d := min (r ^ 5) (ε / (C + 1))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hUpper : Tendsto (fun n ↦ (A * B / d) * (Real.sqrt (W n))⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW)).const_mul (A * B / d)
    simpa only [Function.comp_apply, mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hW.eventually_ge_atTop 1, hQ, hAspect, hMom] with n hWn hn hL hM
  let μ : Measure (Fin (L n) → X) := ν n
  let z := Real.sqrt (W n)
  let t := z⁻¹
  let S (x : Fin (L n) → X) := ∑ i, ‖(x i, x (next n i))‖ ^ 5
  let R (x : Fin (L n) → X) := (W n * |t| ^ 5) * S x
  have hWp : 0 < W n := zero_lt_one.trans_le hWn
  have hz : 0 < z := Real.sqrt_pos.mpr hWp
  have hScale : W n * |t| ^ 5 = (W n * z)⁻¹ := by
    unfold t
    rw [abs_of_nonneg (inv_nonneg.mpr hz.le), inv_pow, ← Real.sq_sqrt hWp.le]
    change z ^ 2 * (z ^ 5)⁻¹ = (z ^ 2 * z)⁻¹
    field_simp
  have hS (x : Fin (L n) → X) : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hR (x : Fin (L n) → X) : 0 ≤ R x := mul_nonneg
    (mul_nonneg hWp.le (pow_nonneg (abs_nonneg _) _)) (hS x)
  have hIntS : Integrable S μ := integrable_finsetSum _ (fun i _ ↦ (hM i).1)
  have hIntR : Integrable R μ := hIntS.const_mul _
  have hMean : (∫ x, R x ∂μ) ≤ A * B * z⁻¹ := by
    change (∫ x, (W n * |t| ^ 5) * S x ∂μ) ≤ _
    rw [integral_const_mul, hScale]
    have hM' : (∫ x, S x ∂μ) ≤ (L n : ℝ) * B := by
      unfold S
      rw [integral_finsetSum _ (fun i _ ↦ (hM i).1)]
      calc
        _ ≤ ∑ _ : Fin (L n), B := Finset.sum_le_sum fun i _ ↦ (hM i).2
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (W n * z)⁻¹ * ((L n : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hM' (by positivity)
      _ ≤ (W n * z)⁻¹ * ((A * W n) * B) := by gcongr
      _ = _ := by field_simp
  have hSmall (x : Fin (L n) → X) (hx : R x < d) :
      W n * |crossoverCyclicFrameTaylorError (q n) (next n) x t| ≤ ε := by
    have hPairs (i : Fin (L n)) : ‖t • (x i, x (next n i))‖ ≤ r := by
      have hi : ‖(x i, x (next n i))‖ ^ 5 ≤ S x :=
        Finset.single_le_sum (f := fun j : Fin (L n) ↦ ‖(x j, x (next n j))‖ ^ 5)
          (fun j _ ↦ by positivity) (Finset.mem_univ i)
      have hNorm : ‖t • (x i, x (next n i))‖ ^ 5 ≤ R x := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
        change _ ≤ W n * |t| ^ 5 * S x
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hWn
      by_contra! hBad
      exact (not_lt_of_ge (hNorm.trans (hx.le.trans (min_le_left _ _))))
        (pow_lt_pow_left₀ hBad hr.le (by decide : (5 : ℕ) ≠ 0))
    have hT := mul_le_mul_of_nonneg_left (hBound hn.1 hn.2 (next n) x t hPairs) hWp.le
    change W n * |crossoverCyclicFrameTaylorError (q n) (next n) x t| ≤ _ at hT
    refine hT.trans ?_
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow]
    rw [← Finset.mul_sum]
    change W n * (C * (|t| ^ 5 * S x)) ≤ ε
    rw [show W n * (C * (|t| ^ 5 * S x)) = C * R x by unfold R; ring]
    calc
      _ ≤ (C + 1) * R x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hR x)
      _ ≤ (C + 1) * (ε / (C + 1)) := by
        exact mul_le_mul_of_nonneg_left (hx.le.trans (min_le_right _ _)) (by positivity)
      _ = _ := by field_simp
  have hSub : {x | ε < W n * |crossoverCyclicFrameTaylorError (q n) (next n) x t|} ⊆
      {x | d ≤ R x} := by
    intro x hx
    exact le_of_not_gt (fun h ↦ (not_lt_of_ge (hSmall x h)) hx)
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hR) hIntR d
  change μ.real {x | ε < W n * |crossoverCyclicFrameTaylorError (q n) (next n) x t|} ≤ A * B / d * z⁻¹
  calc
    _ ≤ μ.real {x | d ≤ R x} := measureReal_mono hSub
    _ ≤ (∫ x, R x ∂μ) / d := (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hMark)
    _ ≤ (A * B * z⁻¹) / d := div_le_div_of_nonneg_right hMean hd.le
    _ = _ := by ring

end NHBandPoisson
