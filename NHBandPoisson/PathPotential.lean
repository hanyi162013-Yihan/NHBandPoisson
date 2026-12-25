module

public import NHBandPoisson.PathEnergyScores

/-! The open path energy as a function of independent log increments. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

noncomputable def openPathVertexLeft {n : ℕ} (y : Fin n → ℝ) (b : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, if i.succ = b then Real.exp (-y i) else 0

noncomputable def openPathVertexRight {n : ℕ} (y : Fin n → ℝ) (b : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, if i.castSucc = b then Real.exp (y i) else 0

noncomputable def openPathVertexRatio {n : ℕ} (y : Fin n → ℝ) (b : Fin (n+1)) : ℝ :=
  1 + openPathVertexLeft y b + openPathVertexRight y b

theorem openPathVertexRatio_pos {n : ℕ} (y : Fin n → ℝ) (b : Fin (n+1)) :
    0 < openPathVertexRatio y b := by
  have hL : 0 ≤ openPathVertexLeft y b :=
    Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  have hR : 0 ≤ openPathVertexRight y b :=
    Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  unfold openPathVertexRatio
  linarith

@[simp] theorem openPathVertexRight_castSucc {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    openPathVertexRight y i.castSucc = Real.exp (y i) := by
  simp [openPathVertexRight]

@[simp] theorem openPathVertexLeft_succ {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    openPathVertexLeft y i.succ = Real.exp (-y i) := by
  simp [openPathVertexLeft]

theorem openPathVertexLeft_castSucc {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    openPathVertexLeft y i.castSucc = openPathLeftNeighborRatio y i := by
  unfold openPathVertexLeft openPathLeftNeighborRatio
  by_cases h : 0 < i.val
  · let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : j.succ = i.castSucc := by apply Fin.ext; simp [j]; omega
    rw [dite_eq_left h, Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hk
      have hne : k.succ ≠ i.castSucc := fun he ↦ hk (Fin.succ_inj.mp (he.trans hj.symm))
      simp [hne]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.succ ≠ i.castSucc := fun he ↦ by
      have hv := congrArg Fin.val he
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    simp [hne]

theorem openPathVertexRight_succ {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    openPathVertexRight y i.succ = openPathRightNeighborRatio y i := by
  unfold openPathVertexRight openPathRightNeighborRatio
  by_cases h : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,h⟩
    have hj : j.castSucc = i.succ := Fin.ext rfl
    rw [dite_eq_left h, Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hk
      have hne : k.castSucc ≠ i.succ := fun he ↦ hk (Fin.castSucc_inj.mp (he.trans hj.symm))
      simp [hne]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.castSucc ≠ i.succ := fun he ↦ by
      have hv := congrArg Fin.val he
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      have := k.isLt
      omega
    simp [hne]

/-- The path potential with one coefficient per vertex, including the
adjusted terminal coefficient of Appendix D. -/
noncomputable def openPathPotential {n : ℕ} (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ b, ratioEnergy (q b) (openPathVertexRatio y b)

theorem openPathEdgeScore_eq_slope {n : ℕ} (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    openPathEdgeScore q y i =
      Real.exp (y i) * ratioEnergySlope (q i.castSucc) (openPathVertexRatio y i.castSucc) -
      Real.exp (-y i) * ratioEnergySlope (q i.succ) (openPathVertexRatio y i.succ) := by
  have hL : openPathVertexRatio y i.castSucc =
      1 + Real.exp (y i) + openPathLeftNeighborRatio y i := by
    rw [openPathVertexRatio, openPathVertexLeft_castSucc, openPathVertexRight_castSucc]
    ring
  have hR : openPathVertexRatio y i.succ =
      1 + Real.exp (-y i) + openPathRightNeighborRatio y i := by
    simp [openPathVertexRatio, openPathVertexRight_succ]
  have he (q a b : ℝ) (h : 1+a+b ≠ 0) :
      bondResponse q a b = a * ratioEnergySlope q (1+a+b) := by
    unfold bondResponse ratioEnergySlope
    field_simp
  rw [openPathEdgeScore, he _ _ _ (hL ▸ (openPathVertexRatio_pos y i.castSucc).ne'),
    he _ _ _ (hR ▸ (openPathVertexRatio_pos y i.succ).ne'), ← hL, ← hR]

set_option maxHeartbeats 850000 in
/-- The gradient of the path potential in the independent log increments
is exactly the vector of edge scores. -/
theorem hasDerivAt_openPathPotential {n : ℕ} (q : Fin (n+1) → ℝ) (x h : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ openPathPotential q (fun i ↦ x i + u*h i))
      (∑ i, h i * openPathEdgeScore q (fun j ↦ x j + t*h j) i) t := by
  let y (u : ℝ) (i : Fin n) := x i + u*h i
  let L (i : Fin n) (b : Fin (n+1)) := if i.succ=b then Real.exp (-y t i)*(-h i) else 0
  let R (i : Fin n) (b : Fin (n+1)) := if i.castSucc=b then Real.exp (y t i)*h i else 0
  let A (b : Fin (n+1)) := ratioEnergySlope (q b) (openPathVertexRatio (y t) b)
  have hL (b : Fin (n+1)) : HasDerivAt (fun u ↦ openPathVertexLeft (y u) b) (∑ i, L i b) t := by
    apply HasDerivAt.fun_sum
    intro i _
    by_cases hi : i.succ=b
    · simpa only [L, ite_eq_left hi] using hasDerivAt_exp_neg_affine (x i) (h i) t
    · simpa only [L, ite_eq_right hi] using hasDerivAt_const t (0 : ℝ)
  have hR (b : Fin (n+1)) : HasDerivAt (fun u ↦ openPathVertexRight (y u) b) (∑ i, R i b) t := by
    apply HasDerivAt.fun_sum
    intro i _
    by_cases hi : i.castSucc=b
    · simpa only [R, ite_eq_left hi] using hasDerivAt_exp_affine (x i) (h i) t
    · simpa only [R, ite_eq_right hi] using hasDerivAt_const t (0 : ℝ)
  have hD (b : Fin (n+1)) :
      HasDerivAt (fun u ↦ openPathVertexRatio (y u) b) ((∑ i, L i b)+(∑ i, R i b)) t := by
    have h := ((hL b).const_add 1).fun_add (hR b)
    exact h
  have hEach (b : Fin (n+1)) :
      HasDerivAt (fun u ↦ ratioEnergy (q b) (openPathVertexRatio (y u) b))
        (A b * ((∑ i, L i b)+(∑ i, R i b))) t := by
    change HasDerivAt (ratioEnergy (q b) ∘ (fun u ↦ openPathVertexRatio (y u) b)) _ t
    exact (hasDerivAt_ratioEnergy (s := q b) (openPathVertexRatio_pos (y t) b).ne').comp t (hD b)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ ↦ hEach b)
  have hEq : (∑ b, A b * ((∑ i, L i b)+(∑ i, R i b))) =
      ∑ i, h i * openPathEdgeScore q (y t) i := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b i ↦ A b * L i b), Finset.sum_comm (f := fun b i ↦ A b * R i b),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [openPathEdgeScore_eq_slope]
    simp only [L,R,mul_ite,mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    unfold A
    ring
  rw [hEq] at hsum
  exact hsum

end NHBandPoisson
