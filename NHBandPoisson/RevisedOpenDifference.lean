module

public import NHBandPoisson.RevisedOpenFunctional

/-! The elementary two-mark cancellation in C.4. The factor R is the
remaining fraction of a cell after removal of the other mark. Thus the
same computation covers a repeated edge. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem product_sum (u : X → ℝ) (v : Y → ℝ) :
    ∑ i, ∑ j, u i * v j = (∑ i, u i) * (∑ j, v j) := by
  rw [sum_mul]
  simp only [mul_sum]

private theorem bound_prod {x y z w : ℝ} (hx : |x| ≤ z) (hy : |y| ≤ w) :
    |x*y| ≤ z*w := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem bound_sum {u a : X → ℝ} {ε K : ℝ} (hu : ∀ i, |u i| ≤ K * a i)
    {f : X → ℝ} (hf : ∀ i, |f i| ≤ ε) :
    |∑ i, u i * f i| ≤ K * ε * ∑ i, a i := by
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ ↦ (bound_prod (hu i) (hf i)).trans_eq (by ring)

theorem second_difference {u a : X → ℝ} {v b : Y → ℝ} {K ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hu : ∀ i, |u i| ≤ K * a i) (hv : ∀ j, |v j| ≤ K * b j)
    (huc : |∑ i, u i| ≤ K * ε * ∑ i, a i) (hvc : |∑ j, v j| ≤ K * δ * ∑ j, b j)
    {x : ℝ} {l : X → ℝ} {r : Y → ℝ} {f R : X → Y → ℝ}
    (hx : |x| ≤ 1) (hl : ∀ i, |l i - x| ≤ ε) (hr : ∀ j, |r j - x| ≤ δ)
    (hf : ∀ i j, |f i j| ≤ 1) (hm : ∀ i j, |f i j - l i - r j + x| ≤ ε * δ)
    (hR : ∀ i j, 1/2 ≤ R i j ∧ |R i j - 1| ≤ ε * δ) :
    |∑ i, ∑ j, u i * v j * (R i j * f i j)| ≤
      10*K^2*ε*δ * ∑ i, ∑ j, a i * b j * R i j := by
  let m := fun i j ↦ (R i j - 1) * f i j + (f i j - l i - r j + x)
  have hm' (i j) : |m i j| ≤ 2 * ε * δ :=
    (abs_add_le _ _).trans
      ((add_le_add (bound_prod (hR i j).2 (hf i j)) (hm i j)).trans_eq (by ring))
  let T := K^2*ε*δ * ((∑ i, a i) * ∑ j, b j)
  have hmain : |∑ i, ∑ j, u i * v j * m i j| ≤ 2*T := by
    unfold T
    rw [← product_sum a b, mul_sum, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [mul_sum,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun j _ ↦
      (bound_prod (bound_prod (hu i) (hv j)) (hm' i j)).trans_eq (by ring)
  have h₁ : |(∑ i, u i * (l i-x)) * (∑ j, v j)| ≤ T :=
    (bound_prod (bound_sum hu hl) hvc).trans_eq (by unfold T; ring)
  have h₂ : |(∑ i, u i) * (∑ j, v j * (r j-x))| ≤ T :=
    (bound_prod huc (bound_sum hv hr)).trans_eq (by unfold T; ring)
  have h₃ : |(∑ i, u i) * (∑ j, v j) * x| ≤ T :=
    (bound_prod (bound_prod huc hvc) hx).trans_eq (by unfold T; ring)
  have he :
      ∑ i, ∑ j, u i * v j * (R i j * f i j) =
      (∑ i, ∑ j, u i * v j * m i j) +
      (∑ i, u i * (l i-x)) * (∑ j, v j) +
      (∑ i, u i) * (∑ j, v j * (r j-x)) +
      (∑ i, u i) * (∑ j, v j) * x := by
    simp only [sum_mul]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold m
    ring
  have hcomp : (∑ i, a i) * (∑ j, b j) ≤ 2 * ∑ i, ∑ j, a i * b j * R i j := by
    rw [← product_sum, mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ by
      linarith only [mul_le_mul_of_nonneg_left (hR i j).1 (mul_nonneg (ha i) (hb j))]
  rw [he]
  calc
    _ ≤ 2*T+T+T+T := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmain h₁)) h₂)) h₃)
    _ = (5*K^2*ε*δ) * ((∑ i, a i) * ∑ j, b j) := by unfold T; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ 5*K^2*ε*δ)).trans_eq (by ring)

end NHBandPoisson.RevisedOpen
