module

public import NHBandPoisson.OpenPathCompensatedLocalIntegrals

/-! Sum the Gaussian envelope bounds over the shells between two open
increment cubes. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

private theorem setIntegral_le_tsum_of_subset_iUnion
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hI : Integrable f μ) (hPos : ∀ x, 0 ≤ f x)
    {S : Set X} (hS : MeasurableSet S) {U : ℕ → Set X} (hU : ∀ j, MeasurableSet (U j))
    (hSub : S ⊆ ⋃ j, U j) {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) (hSum : Summable B)
    (hBound : ∀ j, (∫ x in U j, f x ∂μ) ≤ B j) :
    (∫ x in S, f x ∂μ) ≤ ∑' j, B j := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hF (A : Set X) (hA : MeasurableSet A) :
      ν A = ENNReal.ofReal (∫ x in A, f x ∂μ) := by
    unfold ν
    rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ hPos)]
  have h := (measure_mono (μ := ν) hSub).trans (measure_iUnion_le U)
  rw [hF S hS] at h
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hB)).mp
  refine h.trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hB hSum]
  exact ENNReal.tsum_le_tsum fun j ↦ (hF _ (hU j)).trans_le (ENNReal.ofReal_le_ofReal (hBound j))

private theorem openPathIncrementCube_mono {n : ℕ} {u v : ℝ} (h : u ≤ v) :
    openPathIncrementCube n u ⊆ openPathIncrementCube n v :=
  fun _ hx ↦ mem_openPathIncrementCube.mpr fun i ↦ (mem_openPathIncrementCube.mp hx i).trans h

theorem setIntegral_scaledOpenPathCompensatedDensity_between_cubes_le
    {q r W L A R ρ : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hR : 0 < R) (hRρ : R ≤ ρ) (hRad : 1 ≤ Real.sqrt W * R)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ}
    (hI : Integrable (scaledOpenPathCompensatedDensity q r W H))
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (hCubic : ∀ T ∈ Icc 0 ρ, ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ T) →
      |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
        A * T * ∑ i, y i ^ 2)
    (hb : openPathLocalPrecisionDecrease q A L ρ ≤ 1 / 2)
    (hPadding : 2 * openPathLocalGaussianLoss q A L * ((n + 1 : ℕ) : ℝ) ≤
      (2 * (1 - q) / 9) * W * R / 8) :
    let e := Real.exp (-((2 * (1 - q) / 9) * W * R ^ 2 / 8))
    (∫ x in openPathIncrementCube n (Real.sqrt W * ρ) ∩ (openPathIncrementCube n (Real.sqrt W * R))ᶜ,
      scaledOpenPathCompensatedDensity q r W H x) ≤
      (2 * ((n + 1 : ℕ) : ℝ) * e / (1 - e)) *
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) := by
  classical
  intro e
  let M : ℝ := (n + 1 : ℕ)
  let a := 2 * (1 - q) / 9
  let K := openPathLocalGaussianLoss q A L
  let s := Real.sqrt W
  let f := scaledOpenPathCompensatedDensity q r W H
  let g := openPathFlatGaussianWeight (n := n) q
  let Z := ∫ x, g x
  let U := openPathIncrementCube n (s * ρ) ∩ (openPathIncrementCube n (s * R))ᶜ
  let S (j : ℕ) := ((j + 1 : ℕ) : ℝ) * R
  let T (j : ℕ) := min ρ (((j + 2 : ℕ) : ℝ) * R)
  let C (j : ℕ) := openPathIncrementCube n (s * T j) ∩ (openPathIncrementCube n (s * S j))ᶜ
  have hU : MeasurableSet U := (measurableSet_openPathIncrementCube n _).inter
    (measurableSet_openPathIncrementCube n _).compl
  have hC (j : ℕ) : MeasurableSet (C j) := (measurableSet_openPathIncrementCube n _).inter
    (measurableSet_openPathIncrementCube n _).compl
  have hs := Real.sqrt_pos.mpr hW
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hK : 0 ≤ K := by unfold K openPathLocalGaussianLoss; positivity
  have hZ : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have he₀ : 0 < e := Real.exp_pos _
  have he₁ : e < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hSub : U ⊆ ⋃ j, C j := by
    intro x hx
    let P (j : ℕ) := x ∈ openPathIncrementCube n (s * S j)
    have hP : ∃ j, P j := by
      let v := ∑ i, |x i|
      obtain ⟨j, hj⟩ := exists_nat_gt (v / (s * R))
      have hJ := ((div_lt_iff₀ (mul_pos hs hR)).mp hj).le
      refine ⟨j, mem_openPathIncrementCube.mpr fun i ↦ ?_⟩
      have hi : |x i| ≤ v := Finset.single_le_sum (fun l _ ↦ abs_nonneg (x l)) (Finset.mem_univ i)
      refine hi.trans (hJ.trans ?_)
      have hCj : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      calc
        _ ≤ ((j + 1 : ℕ) : ℝ) * (s * R) :=
          mul_le_mul_of_nonneg_right hCj (mul_nonneg hs.le hR.le)
        _ = _ := by unfold S; ring
    have hj : Nat.find hP ≠ 0 := by
      intro h0
      have h := Nat.find_spec hP
      rw [h0] at h
      apply hx.2
      simpa only [P, S, zero_add, Nat.cast_one, one_mul] using h
    obtain ⟨j, hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hUpper : x ∈ openPathIncrementCube n (s * ((j + 2 : ℕ) : ℝ) * R) := by
      have h := Nat.find_spec hP
      rw [hj'] at h
      change x ∈ openPathIncrementCube n (s * (((j + 2 : ℕ) : ℝ) * R)) at h
      simpa only [mul_assoc] using h
    have hLower : x ∉ openPathIncrementCube n (s * S j) :=
      Nat.find_min hP (by rw [hj']; exact Nat.lt_succ_self _)
    apply mem_iUnion.mpr
    refine ⟨j, ?_, hLower⟩
    apply mem_openPathIncrementCube.mpr
    intro i
    unfold T
    rw [mul_min_of_nonneg _ _ hs.le]
    exact le_min (mem_openPathIncrementCube.mp hx.1 i)
      (by simpa only [mul_assoc] using mem_openPathIncrementCube.mp hUpper i)
  have hShell (j : ℕ) : (∫ x in C j, f x) ≤ (2 * M * e ^ (j + 1)) * Z := by
    have hSR : R ≤ S j := le_mul_of_one_le_left hR.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
    have hTR : R ≤ T j := le_min hRρ (le_mul_of_one_le_left hR.le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (j + 1))))
    have hST : T j ≤ 2 * S j := by
      refine (min_le_right _ _).trans ?_
      unfold S
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hR.le]
    have hTρ : T j ≤ ρ := min_le_left _ _
    have hT0 : 0 ≤ T j := hR.le.trans hTR
    have hTS : 0 ≤ S j := hR.le.trans hSR
    have hPrec : openPathLocalPrecisionDecrease q A L (T j) ≤ 1 / 2 := by
      refine le_trans ?_ hb
      unfold openPathLocalPrecisionDecrease
      exact mul_le_mul_of_nonneg_left hTρ (by positivity)
    have hRad' : 1 ≤ s * T j := hRad.trans (mul_le_mul_of_nonneg_left hTR hs.le)
    have hLocal := setIntegral_scaledOpenPathCompensatedDensity_shell_le hq hq' hW hL hA hT0 hTS hRad'
      hI hLip (hCubic (T j) ⟨hT0, hTρ⟩) hPrec
    have hLoss : K * M * T j ≤ a * W * (S j) ^ 2 / 8 := by
      calc
        _ ≤ K * M * (2 * S j) := mul_le_mul_of_nonneg_left hST (mul_nonneg hK (Nat.cast_nonneg _))
        _ = (2 * K * M) * S j := by ring
        _ ≤ (a * W * R / 8) * S j := mul_le_mul_of_nonneg_right hPadding hTS
        _ ≤ (a * W * S j / 8) * S j :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSR (mul_nonneg ha.le hW.le)) (by norm_num)) hTS
        _ = _ := by ring
    have hPow : ((j + 1 : ℕ) : ℝ) * R ^ 2 ≤ (S j) ^ 2 := by
      unfold S
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)) (by norm_num)) (sq_nonneg _)
    have hExp : Real.exp (K * M * T j - a * W * (S j) ^ 2 / 4) ≤ e ^ (j + 1) := by
      unfold e
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hPow' := mul_le_mul_of_nonneg_left hPow (mul_nonneg ha.le hW.le)
      change K * M * T j - a * W * (S j) ^ 2 / 4 ≤ ((j + 1 : ℕ) : ℝ) * -(a * W * R ^ 2 / 8)
      linarith only [hLoss, hPow']
    exact hLocal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (by positivity)) hZ)
  let B (j : ℕ) := (2 * M * Z) * e ^ j * e
  have hGeo : Summable (fun j : ℕ ↦ e ^ j) := summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_pos he₀])
  have hBs : Summable B := (hGeo.mul_left _).mul_right _
  have hBI (j : ℕ) : 0 ≤ B j := by unfold B; positivity [he₀, hZ]
  have hBound (j : ℕ) : (∫ x in C j, f x) ≤ B j := (hShell j).trans_eq (by unfold B; rw [pow_succ]; ring)
  refine (setIntegral_le_tsum_of_subset_iUnion volume hI (fun _ ↦ (Real.exp_pos _).le) hU hC hSub hBI hBs hBound).trans_eq ?_
  unfold B
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one he₀.le he₁]
  ring

end NHBandPoisson
