module

public import NHBandPoisson.PoissonTailWindow

/-! The block estimate in Lemma 7.1. Each nearby block pays for one
unit either through a large inverse ratio, or through its product of
left and right masses. This handles both ends of the path. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeTailCost_window (hW : 0 < W) (k : Fin n) {v : BandVector W n}
    {T : ℝ} (h : probeTailCost k v ≤ T) :
    (∑ j ∈ probeWindow W k, Real.sqrt (blockMass v k / blockMass v j)) ≤ T*W := by
  apply (div_le_iff₀ (show (0:ℝ)<W by exact_mod_cast hW)).mp
  refine le_trans ?_ h
  unfold probeTailCost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

private theorem probeMass_product {a b x y s : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : 0<x) (hy : 0<y) (hs : 0<s) :
    a*b ≤ (Real.sqrt (a/x) + Real.sqrt (b/y))/s * (a*b) + s^4 * (x*y) := by
  by_cases h : s ≤ Real.sqrt (a/x) + Real.sqrt (b/y)
  · exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_left (by positivity) ((one_le_div hs).mpr h)) (by positivity)
  have h₁ : a ≤ s^2*x := (div_le_iff₀ hx).mp
    (by nlinarith [Real.sq_sqrt (div_pos ha hx).le,Real.sqrt_nonneg (a/x),Real.sqrt_nonneg (b/y)])
  have h₂ : b ≤ s^2*y := (div_le_iff₀ hy).mp
    (by nlinarith [Real.sq_sqrt (div_pos hb hy).le,Real.sqrt_nonneg (a/x),Real.sqrt_nonneg (b/y)])
  exact le_add_of_nonneg_of_le (by positivity)
    ((mul_le_mul h₁ h₂ hb.le (by positivity)).trans_eq (by ring))

theorem probeMass_window_product (hW : 0<W) (hn : W≤n) (k : Fin n)
    {v u : BandVector W n} (hv : ∀ j,0 < blockMass v j) (hu : ∀ j,0 < blockMass u j)
    {T : ℝ} (hT : 0<T) (hr : probeTailCost k v ≤ T) (hl : probeTailCost k u ≤ T) :
    W * (blockMass v k * blockMass u k) ≤
      2 * (4*T)^4 * ∑ j, openKernelNeighborMass v j * blockMass u j := by
  let S := probeWindow W k
  let f (w : BandVector W n) (j : Fin n) := Real.sqrt (blockMass w k / blockMass w j)
  let p := blockMass v k * blockMass u k
  let g (j : Fin n) := openKernelNeighborMass v j * blockMass u j
  have hp : 0 ≤ p := mul_nonneg (hv k).le (hu k).le
  have hg (j : Fin n) : 0 ≤ g j :=
    mul_nonneg ((hv j).le.trans (blockMass_le_openKernelNeighborMass _ _)) (hu j).le
  have hc : (W:ℝ) ≤ S.card := by exact_mod_cast probeWindow_card_ge hn k
  have hq : (∑ j ∈ S,(f v j+f u j))/(4*T) ≤ W/2 := by
    rw [div_le_iff₀ (by positivity : 0<4*T),Finset.sum_add_distrib]
    exact (add_le_add (probeTailCost_window hW k hr)
      (probeTailCost_window hW k hl)).trans_eq (by ring)
  have h : W*p ≤ (W/2)*p + (4*T)^4 * ∑ j,g j := by
    calc
      _ ≤ ∑ _j ∈ S, p := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc hp
      _ ≤ ∑ j ∈ S, ((f v j+f u j)/(4*T)*p + (4*T)^4*g j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (probeMass_product (hv k) (hu k) (hv j) (hu j)
          (by positivity : 0<4*T)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (blockMass_le_openKernelNeighborMass v j) (hu j).le)
            (by positivity)))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_right hq hp)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun j _ _ ↦ hg j) (by positivity))
  change W*p ≤ 2*(4*T)^4 * ∑ j,g j
  linarith

def probeBlockFactor (B : ℝ) := B^2 * (2 * (4 * B^3)^4)

theorem probeBlockFactor_pos {B : ℝ} (hB : 0<B) : 0 < probeBlockFactor B := by
  unfold probeBlockFactor
  positivity

def probeBlockMark (v u : BandVector W n) (c : ℝ) (k : Fin n) :=
  (openKernelNeighborMass v k * blockMass u k) * c

theorem probeBlockMark_nonneg (v u : BandVector W n) {c : ℝ} (hc : 0≤c) (k : Fin n) :
    0 ≤ probeBlockMark v u c k := by
  unfold probeBlockMark openKernelNeighborMass blockMass
  positivity

theorem probeBlockMark_transpose (k : Fin n) {v u : BandVector W n}
    (hv : 0 < blockMass v k) {c B : ℝ} (hc : 0 ≤ c) (hr : probeTailCost k v ≤ B) :
    probeBlockMark v u c k ≤ B^2 * probeBlockMark u v c k := by
  have hu : 0 ≤ blockMass u k := by unfold blockMass; positivity
  unfold probeBlockMark
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (probeTailCost_neighbor hv hr) (blockMass_le_openKernelNeighborMass u k)
      hu (by positivity)) hc).trans_eq (by ring)

theorem probeBlockMark_le (hW : 0<W) (hn : W≤n) (k : Fin n)
    {v u : BandVector W n} (hv : ∀ j,0 < blockMass v j) (hu : ∀ j,0 < blockMass u j)
    {B c : ℝ} (hB : 1 ≤ B) (hc : 0 ≤ c) (hr : probeTailCost k v ≤ B)
    (hl : probeTailCost k u ≤ B^3) :
    W * probeBlockMark v u c k ≤ probeBlockFactor B * ∑ j,probeBlockMark v u c j := by
  have hB' : 0<B := by linarith
  have hb : B ≤ B^3 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hB (by decide : 1 ≤ 3))
  have h := probeMass_window_product hW hn k hv hu (by positivity : 0<B^3) (hr.trans hb) hl
  unfold probeBlockFactor probeBlockMark
  rw [← Finset.sum_mul]
  calc
    _ ≤ W * (B^2 * blockMass v k * blockMass u k * c) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (probeTailCost_neighbor (hv k) hr) (hu k).le) hc) (by positivity)
    _ = B^2 * (W * (blockMass v k * blockMass u k)) * c := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg B)) hc).trans_eq
      (by ring)

end NHBandPoisson

