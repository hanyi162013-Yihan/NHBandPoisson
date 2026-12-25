module

public import NHBandPoisson.PathBoundaryBarrier
public import NHBandPoisson.PathScoreClipping

/-! The open-chain small-score estimate in Lemma 6.1. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def openPathLeftNeighborRatio {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then Real.exp (-y ⟨i.val-1,by have := i.isLt; omega⟩) else 0

noncomputable def openPathRightNeighborRatio {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val+1 < n then Real.exp (y ⟨i.val+1,h⟩) else 0

/-- The edge score uses a zero exterior mass at the two endpoints. -/
noncomputable def openPathEdgeScore {n : ℕ} (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  bondResponse (q i.castSucc) (Real.exp (y i)) (openPathLeftNeighborRatio y i) -
    bondResponse (q i.succ) (Real.exp (-y i)) (openPathRightNeighborRatio y i)

private theorem openPathNeighborRatios_bounded {n : ℕ} (y : Fin n → ℝ) (i : Fin n)
    {a : ℝ} (h : ∀ j, |y j| ≤ a) :
    (0 ≤ openPathLeftNeighborRatio y i ∧ openPathLeftNeighborRatio y i ≤ Real.exp a) ∧
      (0 ≤ openPathRightNeighborRatio y i ∧ openPathRightNeighborRatio y i ≤ Real.exp a) := by
  constructor
  · unfold openPathLeftNeighborRatio
    split
    · exact ⟨Real.exp_nonneg _,Real.exp_le_exp.mpr (neg_le_abs _ |>.trans (h _))⟩
    · exact ⟨le_rfl,Real.exp_nonneg _⟩
  · unfold openPathRightNeighborRatio
    split
    · exact ⟨Real.exp_nonneg _,Real.exp_le_exp.mpr ((le_abs_self _).trans (h _))⟩
    · exact ⟨le_rfl,Real.exp_nonneg _⟩

/-- The steepest bond on an open path satisfies the uniform ratio bound
even when its two energy coefficients differ. -/
theorem openPath_abs_increment_le_logTwenty {n : ℕ} (q : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1)
    (hs : ∀ i, |openPathEdgeScore q y i| ≤ 1/4) :
    ∀ i, |y i| ≤ Real.log 20 := by
  intro i
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |y j|)
    ⟨i,Finset.mem_univ _⟩
  have hmax (j : Fin n) : |y j| ≤ |y k| := hk j (Finset.mem_univ _)
  have hScore := hs k
  let r := Real.exp |y k|
  obtain ⟨⟨hla,hlb⟩,⟨hra,hrb⟩⟩ := openPathNeighborRatios_bounded y k hmax
  have hR : r ≤ 20 := by
    by_contra! h
    have hbig : 20 ≤ r := h.le
    by_cases hy : 0 ≤ y k
    · have he : r = Real.exp (y k) := by dsimp only [r]; rw [abs_of_nonneg hy]
      have hl := large_ratio_bondResponse_sub_lower (hq₀ k.succ) (hq₁ k.castSucc) hbig hla hlb hra
      rw [he, ← Real.exp_neg] at hl
      exact (not_lt_of_ge ((le_abs_self _).trans hScore)) hl
    · have hy' := le_of_not_ge hy
      have he : r = Real.exp (-y k) := by dsimp only [r]; rw [abs_of_nonpos hy']
      have hl := large_ratio_bondResponse_sub_lower (hq₀ k.castSucc) (hq₁ k.succ) hbig hra hrb hla
      rw [he, ← Real.exp_neg, neg_neg] at hl
      have hn : 1/4 < -openPathEdgeScore q y k := by
        unfold openPathEdgeScore
        linarith
      exact (not_lt_of_ge ((neg_le_abs _).trans hScore)) hn
  have hExp : Real.exp |y k| ≤ Real.exp (Real.log 20) := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 20)]
    exact hR
  exact (hmax i).trans (Real.exp_le_exp.mp hExp)

private theorem openPathEdgeScore_eq_localScore {n : ℕ} (q : Fin (n+1) → ℝ)
    (y : Fin n → ℝ) (i : Fin n) (hL : 0 < i.val) (hR : i.val+1 < n) {t : ℝ}
    (h₁ : q i.castSucc = t) (h₂ : q i.succ = t) :
    openPathEdgeScore q y i = localScore t
      (y ⟨i.val-1,by have := i.isLt; omega⟩) (y i) (y ⟨i.val+1,hR⟩) := by
  simp only [openPathEdgeScore, openPathLeftNeighborRatio, openPathRightNeighborRatio,
    dite_eq_left hL, dite_eq_left hR, h₁,h₂,localScore]

/-- The geometric boundary-layer conclusion of Lemma 6.1 on a path. The
last coefficient can be decreased, as in the open-kernel density. -/
theorem openPath_increment_le_of_scores {n : ℕ} (q : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    {δ t g : ℝ} (hδ : 0 < δ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1-δ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1)
    (hqi : ∀ b, b ≠ Fin.last n → q b = t)
    (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1/4) (hs : ∀ i, |openPathEdgeScore q y i| ≤ g) :
    ∀ i, |y i| ≤ max ((1000/δ)*g) (Real.log 20 * (14/(14+δ/1000))^pathBondDepth i) := by
  let a (i : Fin n) := |y i|
  let τ : ℝ := 14/(14+δ/1000)
  let G : ℝ := (1000/δ)*g
  have hy := openPath_abs_increment_le_logTwenty q y hq₀ hq₁ (fun i ↦ (hs i).trans hg₁)
  have hτ₀ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ₁ : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  apply local_clipping_le_boundaryBarrier a pathBondDepth (Real.log_nonneg (by norm_num)) hG hτ₀ hτ₁
    (fun i _ ↦ hy i)
  intro i hd hi
  have hL : 0 < i.val := by
    by_contra! h
    exact hd (by unfold pathBondDepth; omega)
  have hR : i.val+1 < n := by
    by_contra! h
    exact hd (by unfold pathBondDepth; omega)
  let L : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  let R : Fin n := ⟨i.val+1,hR⟩
  have h₁ : q i.castSucc = t := hqi _ (fun e ↦ by
    have he := congrArg Fin.val e
    simp only [Fin.val_castSucc, Fin.val_last] at he
    have := i.isLt
    omega)
  have h₂ : q i.succ = t := hqi _ (fun e ↦ by
    have he := congrArg Fin.val e
    simp only [Fin.val_succ, Fin.val_last] at he
    omega)
  have hLoc := pathInterior_clipping_bound (u := y L) (w := y R) hδ ht₀ ht₁ (hy i)
  have heq : localScore t (y L) (y i) (y R) = openPathEdgeScore q y i :=
    (openPathEdgeScore_eq_localScore q y i hL hR h₁ h₂).symm
  rw [heq] at hLoc
  have hb : a i ≤ max G (τ * max (a L) (a R)) :=
    hLoc.trans (max_le_max (mul_le_mul_of_nonneg_left (hs i) (by positivity)) le_rfl)
  have hA : a i ≤ τ * max (a L) (a R) := (le_max_iff.mp hb).resolve_left (not_le.mpr hi)
  by_cases h : a L ≤ a R
  · exact ⟨R,pathBondDepth_le_next_add_one i hR, (max_eq_right h) ▸ hA⟩
  · exact ⟨L,pathBondDepth_le_prev_add_one i hL, (max_eq_left (le_of_not_ge h)) ▸ hA⟩

end NHBandPoisson
