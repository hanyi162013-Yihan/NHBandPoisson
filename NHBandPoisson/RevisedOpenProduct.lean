module

public import NHBandPoisson.RevisedOpenWindow

/-! A product cutoff. Each unit transfer changes a single cell in the
augmented table. The first difference factors off the product over all
other cells, giving the two distinct-cell and repeated-cell estimates. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [DecidableEq I] {M : ℕ} {m : ℝ} {R : I → ℝ}

def cell (B : Table I) (x : I × I) := B x.1 x.2
def dec (x : I × I) (B : Table I) := lowerCell x.1 x.2 B

def productWindow (S : Finset (I × I)) (M : ℕ) (m : ℝ) (R : I → ℝ) (B : Table I) : ℝ :=
  ∏ x ∈ S, window M (R x.2) ((cell B x:ℝ)-m)

variable {S : Finset (I × I)} {x y : I × I} {B : Table I}

theorem cell_dec_other (h : x ≠ y) (B : Table I) :
    cell (dec y B) x = cell B x := by
  have he : ¬(x.1 = y.1 ∧ x.2 = y.2) := fun hh ↦ h (Prod.ext hh.1 hh.2)
  simp [cell,dec,lowerCell,he]

theorem cell_dec_one (h : 0 < cell B x) :
    (cell (dec x B) x:ℝ) - m = (cell B x:ℝ) - m - 1 := by
  have he : cell (dec x B) x = cell B x - 1 := by simp [cell,dec,lowerCell]
  rw [he,Nat.cast_sub h,Nat.cast_one]
  ring

omit [DecidableEq I] in
theorem product_unit (hM : 0 < M) :
    0 ≤ productWindow S M m R B ∧ productWindow S M m R B ≤ 1 :=
  ⟨prod_nonneg fun _ _ ↦ (window_unit hM _ _).1,
    prod_le_one₀ (fun _ _ ↦ (window_unit hM _ _).1) (fun _ _ ↦ (window_unit hM _ _).2)⟩

omit [DecidableEq I] in
theorem product_abs (hM : 0 < M) : |productWindow S M m R B| ≤ 1 := by
  obtain ⟨hl,hu⟩ := product_unit (S := S) (B := B) (m := m) (R := R) hM
  exact (abs_of_nonneg hl).le.trans hu

theorem product_erase (S : Finset (I × I)) (M : ℕ) (m : ℝ) (R : I → ℝ)
    (B : Table I) (x : I × I) :
    productWindow (S.erase x) M m R (dec x B) = productWindow (S.erase x) M m R B := by
  apply prod_congr rfl
  intro y hy
  rw [cell_dec_other (mem_erase.mp hy).1]

theorem product_step (hx : x ∈ S) (hB : 0 < cell B x) :
    productWindow S M m R (dec x B) - productWindow S M m R B =
      (window M (R x.2) ((cell B x:ℝ)-m-1) - window M (R x.2) ((cell B x:ℝ)-m)) *
        productWindow (S.erase x) M m R B := by
  have he (T : Table I) :
      productWindow S M m R T =
        window M (R x.2) ((cell T x:ℝ)-m) * productWindow (S.erase x) M m R T :=
    (mul_prod_erase _ _ hx).symm
  rw [he,he B,product_erase,cell_dec_one hB,sub_mul]

theorem product_diff (hM : 0 < M) (hx : x ∈ S) (hB : 0 < cell B x) :
    |productWindow S M m R (dec x B) - productWindow S M m R B| ≤ (M:ℝ)⁻¹ := by
  rw [product_step hx hB,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (product_abs hM)).trans (window_diff hM _ _)

theorem product_mixed (hM : 0 < M) (hx : x ∈ S) (hy : y ∈ S)
    (hB : 2 ≤ cell B x) (hB' : 2 ≤ cell B y) :
    |productWindow S M m R (dec x (dec y B)) - productWindow S M m R (dec x B)
      - productWindow S M m R (dec y B) + productWindow S M m R B| ≤ 2/(M:ℝ)^2 := by
  have h₀ : 0 < cell B x := by omega
  have h₁ : 0 < cell (dec y B) x := by
    by_cases he : x = y
    · subst y
      have h : cell (dec x B) x = cell B x - 1 := by simp [cell,dec,lowerCell]
      omega
    rw [cell_dec_other he]
    exact h₀
  rw [show ∀ a b c d : ℝ, a-b-c+d = (a-c)-(b-d) by intros; ring,
    product_step hx h₁,product_step hx h₀]
  by_cases he : x = y
  · subst y
    rw [product_erase, cell_dec_one h₀, ← sub_mul, abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (product_abs hM)).trans
    rw [show ∀ a b c : ℝ, a-b-(b-c) = a-b-b+c by intros; ring]
    exact window_second hM _ _
  · rw [cell_dec_other he, ← mul_sub, abs_mul]
    refine (mul_le_mul (window_diff hM _ _) (product_diff hM
      (mem_erase.mpr ⟨Ne.symm he,hy⟩) (by omega : 0 < cell B y)) (abs_nonneg _)
        (by positivity)).trans ?_
    rw [← sq,inv_pow,← one_div]
    exact div_le_div_of_nonneg_right one_le_two (sq_nonneg _)

end NHBandPoisson.RevisedOpen
