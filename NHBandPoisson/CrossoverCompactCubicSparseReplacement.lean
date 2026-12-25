module

public import NHBandPoisson.CrossoverCompactCubicCouplingBound
public import NHBandPoisson.CrossoverCompactGaussianFilter

/-! At fixed bulk distance the compact inverse filter has bounded
absolute sum, so a sparse input replacement has a cubic error
proportional to the number of replaced sites. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

theorem crossoverCompactInverseFilterAbsSum_le {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) {L : ℕ} (hL : 0<L) :
    crossoverCompactInverseFilterAbsSum (ginibreAngularIncrementWeight q)
      (1-ginibreAngularIncrementWeight q) L ≤ 12/δ^2 := by
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  let r := -a/b
  let c := 2*(1-q)/3
  let s := Real.sqrt c
  let w := crossoverScalarARWeight q L
  have hq₁ : q<1 := by linarith only [hBulk,hδ]
  have hs : 0<s := by unfold s c; positivity
  have hs₁ : s≤1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by unfold c; linarith)
  have hD : (∑ j∈Finset.range L,|w j|)≤12/δ^2 := by
    simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
      sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk hL (Nat.zero_le L)
  have h (j : ℕ) : s*|w j| = |(b*(1-r^L))⁻¹| * |r|^j := by
    have hW : w j=s⁻¹*(b*(1-r^L))⁻¹*r^j := crossoverScalarARWeight_eq_compact q hq hq₁ L j
    rw [hW,abs_mul,abs_mul,abs_pow,abs_of_nonneg (inv_nonneg.mpr hs.le),← mul_assoc,← mul_assoc,
      mul_inv_cancel₀ hs.ne',one_mul]
  calc
    _ = s*(∑ j∈Finset.range L,|w j|) := by
      unfold crossoverCompactInverseFilterAbsSum
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (h j).symm
    _ ≤ _ := (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hs₁).trans hD

variable {J : Type*} [Fintype J]
variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem abs_sum_ginibreAngularLogCubic_sub_filtered_le_mismatches
    (p : J≃J) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    {L : ℕ} (hL : 0<L) (x y : J→M) {R : ℝ}
    (hx : ∀ i,‖x i‖≤R) (hy : ∀ i,‖y i‖≤R) :
    let a := ginibreAngularIncrementWeight q
    let X := ginibreCyclicLinearFilterInverse p a (1-a) L x
    let Y := ginibreCyclicLinearFilterInverse p a (1-a) L y
    |(∑ i,(ginibreAngularLogCubic q (X (p i)) (X i)).im)-
      ∑ i,(ginibreAngularLogCubic q (Y (p i)) (Y i)).im| ≤
        (4*(k:ℝ)/9)*(12/δ^2)^3*R^3*((Finset.univ.filter fun i ↦ x i≠y i).card:ℝ) := by
  classical
  intro a X Y
  let d := crossoverCompactInverseFilterAbsSum a (1-a) L
  have hD : d≤12/δ^2 := crossoverCompactInverseFilterAbsSum_le hq hδ hδ' hBulk hL
  have hd : 0≤d := crossoverCompactInverseFilterAbsSum_nonneg a _ _
  let N := (Finset.univ.filter fun i ↦ x i≠y i).card
  have hSum : (∑ i,‖x i-y i‖)≤(N:ℝ)*(2*R) := by
    calc
      _ ≤ ∑ i,if x i≠y i then 2*R else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : x i=y i
        · simp [hi]
        · rw [ite_eq_left hi]
          exact (norm_sub_le _ _).trans ((add_le_add (hx i) (hy i)).trans_eq (two_mul R).symm)
      _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h := abs_sum_ginibreAngularLogCubic_sub_filtered_le p a (1-a) q L x y hx hy
  refine h.trans ?_
  calc
    _ ≤ (2*(k:ℝ)/9)*(12/δ^2)^3*R^2*((N:ℝ)*(2*R)) := by gcongr
    _ = _ := by ring

end NHBandPoisson
