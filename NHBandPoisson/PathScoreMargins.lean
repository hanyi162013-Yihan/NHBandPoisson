module

public import NHBandPoisson.PathPotential

/-! Vertex margins and share bounds for the small-score argument of
Appendix A.2. -/

@[expose] public section

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def openPathVertexMargin (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  1-3*q i/openPathVertexRatio y i

noncomputable def openPathForwardShare (y : Fin n → ℝ) (e : Fin n) : ℝ :=
  Real.exp (y e)/openPathVertexRatio y e.castSucc

noncomputable def openPathReverseShare (y : Fin n → ℝ) (e : Fin n) : ℝ :=
  Real.exp (-y e)/openPathVertexRatio y e.succ

theorem openPathEdgeScore_eq_shareMargin (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) (e : Fin n) :
    openPathEdgeScore q y e=
      openPathForwardShare y e*openPathVertexMargin q y e.castSucc-
        openPathReverseShare y e*openPathVertexMargin q y e.succ := by
  rw [openPathEdgeScore_eq_slope]
  unfold openPathForwardShare openPathReverseShare openPathVertexMargin ratioEnergySlope
  field_simp [(openPathVertexRatio_pos y e.succ).ne',(openPathVertexRatio_pos y e.castSucc).ne']

theorem openPathShare_bounds (y : Fin n → ℝ) (hy : ∀ i, |y i|≤Real.log 20) (e : Fin n) :
    (1/1200≤openPathForwardShare y e ∧ openPathForwardShare y e≤1) ∧
      (1/1200≤openPathReverseShare y e ∧ openPathReverseShare y e≤1) := by
  have hE (x : ℝ) (hx : |x|≤Real.log 20) : 1/20≤Real.exp x ∧ Real.exp x≤20 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<20)]
    constructor
    · rw [one_div,← Real.exp_neg]
      exact Real.exp_le_exp.mpr (abs_le.mp hx).1
    · exact Real.exp_le_exp.mpr (abs_le.mp hx).2
  have hLeft : 0≤openPathLeftNeighborRatio y e ∧ openPathLeftNeighborRatio y e≤20 := by
    unfold openPathLeftNeighborRatio
    split
    · exact ⟨Real.exp_nonneg _,(hE _ (by simpa only [abs_neg] using hy _)).2⟩
    · norm_num
  have hRight : 0≤openPathRightNeighborRatio y e ∧ openPathRightNeighborRatio y e≤20 := by
    unfold openPathRightNeighborRatio
    split
    · exact ⟨Real.exp_nonneg _,(hE _ (hy _)).2⟩
    · norm_num
  have hRatio (s t : ℝ) (hs : 1/20≤s ∧ s≤20) (ht : 0≤t ∧ t≤20) :
      1/1200≤s/(1+s+t) ∧ s/(1+s+t)≤1 := by
    have hp : 0<1+s+t := by linarith [hs.1,ht.1]
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [hs.1,hs.2,ht.2]),(div_le_one hp).mpr (by linarith [ht.1])⟩
  constructor
  · unfold openPathForwardShare
    rw [openPathVertexRatio,openPathVertexLeft_castSucc,openPathVertexRight_castSucc,
      add_right_comm]
    exact hRatio _ _ (hE _ (hy e)) hLeft
  · unfold openPathReverseShare
    rw [openPathVertexRatio,openPathVertexLeft_succ,openPathVertexRight_succ]
    exact hRatio _ _ (hE _ (by simpa only [abs_neg] using hy e)) hRight

theorem openPathVertexMargin_step (q : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, |y i|≤Real.log 20) (e : Fin n) {c : ℝ} (hc : 0≤c)
    (hScore : |openPathEdgeScore q y e|≤c/2400) :
    (c≤openPathVertexMargin q y e.castSucc → c/2400≤openPathVertexMargin q y e.succ) ∧
      (c≤openPathVertexMargin q y e.succ → c/2400≤openPathVertexMargin q y e.castSucc) := by
  obtain ⟨⟨hp₀,hp₁⟩,⟨hs₀,hs₁⟩⟩ := openPathShare_bounds y hy e
  have hg := abs_le.mp hScore
  rw [openPathEdgeScore_eq_shareMargin] at hg
  constructor
  · intro hM
    have hK := mul_le_mul hp₀ hM hc (by linarith)
    have hP : c/2400≤openPathReverseShare y e*openPathVertexMargin q y e.succ := by
      linarith [hg.2]
    have hNonneg : 0≤openPathVertexMargin q y e.succ :=
      nonneg_of_mul_nonneg_right ((show 0≤c/2400 by positivity).trans hP)
        (show 0<openPathReverseShare y e by linarith)
    exact hP.trans (mul_le_of_le_one_left hNonneg hs₁)
  · intro hM
    have hK := mul_le_mul hs₀ hM hc (by linarith)
    have hP : c/2400≤openPathForwardShare y e*openPathVertexMargin q y e.castSucc := by
      linarith [hg.1]
    have hNonneg : 0≤openPathVertexMargin q y e.castSucc :=
      nonneg_of_mul_nonneg_right ((show 0≤c/2400 by positivity).trans hP)
        (show 0<openPathForwardShare y e by linarith)
    exact hP.trans (mul_le_of_le_one_left hNonneg hp₁)

end NHBandPoisson
