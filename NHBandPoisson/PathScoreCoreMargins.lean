module

public import NHBandPoisson.PathScoreMargins

/-! A positive margin in the central part of a path extends to all
nearby vertices through the small signed scores. -/

@[expose] public section

namespace NHBandPoisson

variable {n : ℕ}

theorem openPathVertexMargin_of_small_incident_increments
    (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (e f : Fin n) (hef : e.succ=f.castSucc) (hq : q e.succ≤1-δ)
    (he : |y e|≤δ/4) (hf : |y f|≤δ/4) :
    δ/2≤openPathVertexMargin q y e.succ := by
  let D := openPathVertexRatio y e.succ
  have hRight : openPathVertexRight y e.succ=Real.exp (y f) := by rw [hef,openPathVertexRight_castSucc]
  have hD : 3-δ/2≤D := by
    dsimp only [D,openPathVertexRatio]
    rw [openPathVertexLeft_succ,hRight]
    have hl := Real.add_one_le_exp (-y e)
    have hr := Real.add_one_le_exp (y f)
    linarith [(abs_le.mp he).2,(abs_le.mp hf).1]
  have hDp := openPathVertexRatio_pos y e.succ
  unfold openPathVertexMargin
  change δ/2≤1-3*q e.succ/D
  apply (le_sub_comm.mp ?_)
  apply (div_le_iff₀ hDp).mpr
  calc
    3*q e.succ ≤ 3*(1-δ) := by linarith
    _ ≤ (1-δ/2)*(3-δ/2) := by nlinarith [sq_nonneg δ]
    _ ≤ (1-δ/2)*D := mul_le_mul_of_nonneg_left hD (by linarith)

theorem openPathVertexMargin_propagate (q : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hy : ∀ e, |y e|≤Real.log 20) (i₀ : Fin (n+1)) {c : ℝ} (hc : 0≤c)
    (hCore : c≤openPathVertexMargin q y i₀) (r : ℕ)
    (hs : ∀ e, |openPathEdgeScore q y e|≤c*(1/2400:ℝ)^r) :
    ∀ i : Fin (n+1), i.val≤ i₀.val+r → i₀.val≤ i.val+r →
      c*(1/2400:ℝ)^r≤openPathVertexMargin q y i := by
  let s : ℝ := 1/2400
  have hS₀ : 0≤s := by dsimp [s]; positivity
  have hS₁ : s≤1 := by dsimp [s]; norm_num
  change ∀ e, |openPathEdgeScore q y e|≤c*s^r at hs
  have hBound (k : ℕ) (hk : k≤r) :
      ∀ i : Fin (n+1), i.val≤ i₀.val+k → i₀.val≤ i.val+k →
        c*s^k≤openPathVertexMargin q y i := by
    induction k with
    | zero =>
      intro i h₁ h₂
      have hi : i=i₀ := Fin.ext (by omega)
      subst i
      simpa using hCore
    | succ k ih =>
      intro i h₁ h₂
      have hk' : k≤r := by omega
      have hStep (e : Fin n) := openPathVertexMargin_step q y hy e (c := c*s^k)
        (by positivity) (by
          rw [show c*s^k/2400=c*s^(k+1) by rw [pow_succ]; dsimp only [s]; ring]
          exact (hs e).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hS₀ hS₁ hk) hc))
      have hNext : c*s^k/2400=c*s^(k+1) := by rw [pow_succ]; dsimp only [s]; ring
      by_cases hNear : i.val≤ i₀.val+k ∧ i₀.val≤ i.val+k
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hS₀ hS₁ (Nat.le_succ _)) hc).trans
          (ih hk' i hNear.1 hNear.2)
      · by_cases hRight : i₀.val+k < i.val
        · let e : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
          have he : e.succ=i := Fin.ext (by simp only [e,Fin.val_succ,Fin.val_castSucc]; omega)
          have hPrev : c*s^k≤openPathVertexMargin q y e.castSucc :=
            ih hk' e.castSucc (by simp only [e,Fin.val_succ,Fin.val_castSucc]; omega) (by simp only [e,Fin.val_succ,Fin.val_castSucc]; omega)
          rw [← he,← hNext]
          exact (hStep e).1 hPrev
        · let e : Fin n := ⟨i.val,by have := i₀.isLt; omega⟩
          have he : e.castSucc=i := Fin.ext rfl
          have hPrev : c*s^k≤openPathVertexMargin q y e.succ :=
            ih hk' e.succ (by simp only [e,Fin.val_succ,Fin.val_castSucc]; omega) (by simp only [e,Fin.val_succ,Fin.val_castSucc]; omega)
          rw [← he,← hNext]
          exact (hStep e).2 hPrev
  exact hBound r le_rfl

end NHBandPoisson
