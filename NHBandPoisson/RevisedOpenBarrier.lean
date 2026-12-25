module

public import NHBandPoisson.RevisedOpenAdjugate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The path supersolution in C.5. We include two exterior edges, and
later restrict to the interior by taking a principal minor. -/

@[expose] public noncomputable section

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ}

/-- Coefficients of a real symmetric two-edge form. -/
structure Block where
  a : ℝ
  b : ℝ
  c : ℝ

def Block.positive (B : Block) : Prop := 0 ≤ B.a ∧ 0 ≤ B.c ∧ B.b ^ 2 ≤ B.a * B.c

def Block.dominant (B : Block) (ρ : ℝ) : Prop :=
  ρ ≤ B.a - |B.b| ∧ ρ ≤ B.c - |B.b|

theorem Block.ratio {B : Block} (h : B.positive) :
    ∃ r : ℝ, 0 < r ∧ |B.b| * r ≤ B.a ∧ |B.b| ≤ B.c * r := by
  obtain ⟨ha,hc,hac⟩ := h
  by_cases hb : B.b = 0
  · exact ⟨1, one_pos, by simpa [hb] using ha, by simpa [hb] using hc⟩
  have hc' : 0 < B.c := hc.lt_of_ne fun h0 ↦ by
    rw [← h0, mul_zero] at hac
    exact (sq_pos_of_ne_zero hb).not_ge hac
  refine ⟨|B.b| / B.c, div_pos (abs_pos.mpr hb) hc', ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hc', ← sq, sq_abs]
    exact hac
  · rw [mul_div_cancel₀ _ hc'.ne']

def prefixRatio (r : Fin n → ℝ) (e : Fin (n+1)) :=
  ∏ k : Fin n, if k.val < e.val then r k else 1

theorem prefixRatio_step (r : Fin n → ℝ) (k : Fin n) :
    prefixRatio r k.succ = prefixRatio r k.castSucc * r k := by
  unfold prefixRatio
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
    ← Finset.prod_erase_mul _ (fun j : Fin n ↦ if j.val < k.castSucc.val then r j else 1)
      (Finset.mem_univ k)]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_refl, ite_true, lt_self_iff_false,
    ite_false, mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j.val ≠ k.val := fun he ↦ (Finset.mem_erase.mp hj).1 (Fin.ext he)
  simp only [le_iff_lt_or_eq, or_iff_left hne]

theorem prefixRatio_pos {r : Fin n → ℝ} (hr : ∀ k, 0 < r k) (e : Fin (n+1)) :
    0 < prefixRatio r e := by
  apply Finset.prod_pos
  intro i _
  split <;> first | exact hr i | exact one_pos

def Interval (A : Finset (Fin n)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ k : Fin n, i ≤ k → k ≤ j → k ∈ A

theorem prefixRatio_plateau {A : Finset (Fin n)} (hA : Interval A)
    {r : Fin n → ℝ} (hr : ∀ i ∈ A, r i = 1) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
    prefixRatio r i.castSucc = prefixRatio r j.castSucc := by
  apply Finset.prod_congr rfl
  intro k _
  simp only [Fin.val_castSucc]
  split_ifs with hki hkj hkj
  · rfl
  · exact hr k (hA j hj i hi k (not_lt.mp hkj) (le_of_lt hki))
  · exact (hr k (hA i hi j hj k (not_lt.mp hki) (le_of_lt hkj))).symm
  · rfl

/-- The ratios on inactive blocks may differ from one. Normalizing the
product at any active block makes every incident active edge equal to one. -/
theorem path_barrier (B : Fin n → Block) {A : Finset (Fin n)} (hA : Interval A)
    (hp : ∀ i, (B i).positive) :
    ∃ d : Fin (n+1) → ℝ, (∀ i, 0 < d i) ∧
      (∀ k ∈ A, d k.castSucc = 1 ∧ d k.succ = 1) ∧
      ∀ k ∉ A, |(B k).b| * d k.succ ≤ (B k).a * d k.castSucc ∧
        |(B k).b| * d k.castSucc ≤ (B k).c * d k.succ := by
  choose u hu hu₁ hu₂ using fun i ↦ Block.ratio (hp i)
  let r := fun i ↦ if i ∈ A then 1 else u i
  have hr (i : Fin n) : 0 < r i := by
    unfold r
    split <;> first | exact one_pos | exact hu i
  have hrA (i) (hi : i ∈ A) : r i = 1 := ite_eq_left hi
  obtain ⟨t, ht, hc⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ A, prefixRatio r i.castSucc = t := by
    by_cases ha : A.Nonempty
    · obtain ⟨j,hj⟩ := ha
      exact ⟨_, prefixRatio_pos hr j.castSucc, fun i hi ↦ prefixRatio_plateau hA hrA hi hj⟩
    · exact ⟨1, one_pos, fun i hi ↦ (ha ⟨i,hi⟩).elim⟩
  let d := fun e ↦ prefixRatio r e / t
  have hd (e) : 0 < d e := div_pos (prefixRatio_pos hr e) ht
  refine ⟨d,hd,?_,?_⟩
  · intro k hk
    simp [d, prefixRatio_step, hc _ hk, hrA _ hk, ht.ne']
  · intro k hk
    have he : d k.succ = u k * d k.castSucc := by
      simp only [d, prefixRatio_step, show r k = u k from ite_eq_right hk]
      ring
    rw [he, ← mul_assoc, ← mul_assoc (B k).c]
    exact ⟨mul_le_mul_of_nonneg_right (hu₁ k) (hd _).le,
      mul_le_mul_of_nonneg_right (hu₂ k) (hd _).le⟩

end NHBandPoisson.RevisedOpen
