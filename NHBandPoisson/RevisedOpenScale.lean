module

public import NHBandPoisson.RevisedOpenRegular

/-! The switch costs at the two boundary edges are absorbed by increasing
the geometric envelope constant. The number of excluded blocks is unchanged. -/

@[expose] public noncomputable section

namespace NHBandPoisson.RevisedOpen

variable {n L : ℕ} {τ : Fin (n+1) → ℝ} {η F θ G : ℝ}

theorem edgeScale_bound (hη : 0 ≤ η) (hθ : 0 < θ) (hθ' : θ < 1)
    (hF : 0 ≤ F) (hL : 1 ≤ F*θ^L)
    (h : ∀ i, 0 ≤ τ i ∧ τ i ≤ envelope η θ F i) (e : Fin n) :
    0 ≤ edgeScale (active (n+1) L) τ e ∧
      edgeScale (active (n+1) L) τ e ≤ envelope η θ F e := by
  have hl : pathBondDepth e ≤ pathBondDepth e.castSucc := by
    simp only [pathBondDepth, Fin.val_castSucc]
    omega
  have hr : pathBondDepth e ≤ pathBondDepth e.succ := by
    simp only [pathBondDepth, Fin.val_succ]
    omega
  have hb (i : Fin (n+1)) (hi : pathBondDepth e ≤ pathBondDepth i) :
      τ i ≤ envelope η θ F e :=
    (h i).2.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_of_le_one hθ.le hθ'.le hi)) hF)
  unfold edgeScale
  split
  · exact ⟨(h e.castSucc).1.trans (le_max_left _ _),
      max_le (hb e.castSucc hl) (hb e.succ hr)⟩
  · next hn =>
    have hd : pathBondDepth e ≤ L := by
      by_contra! hi
      apply hn
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.le.trans hl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.le.trans hr⟩⟩
    exact ⟨zero_le_one,hL.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one hθ.le hθ'.le hd).trans (le_add_of_nonneg_left hη)) hF)⟩

theorem edgeScale_two {δ : ℝ} (hδ : δ ≤ 1)
    (h : ∀ i ∈ active (n+1) L, τ i ≤ δ/48) (e : Fin n) :
    edgeScale (active (n+1) L) τ e ≤ 2 := by
  unfold edgeScale
  split
  · next h' => exact (max_le (h _ h'.1) (h _ h'.2)).trans (by linarith)
  · norm_num

end NHBandPoisson.RevisedOpen
