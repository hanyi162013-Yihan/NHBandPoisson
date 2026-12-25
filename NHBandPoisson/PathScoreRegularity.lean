module

public import NHBandPoisson.PathScoreCoreMargins
public import NHBandPoisson.PathEnergyScores
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Small edge scores force a uniformly regular open-path profile,
including a positive margin at both physical endpoints. -/

@[expose] public section

namespace NHBandPoisson

theorem exists_near_pathScoreCore {n d : ℕ} (hn : 2*d+2 ≤ n) (i : Fin (n+1)) :
    ∃ j : Fin (n+1), d+1 ≤ j.val ∧ j.val ≤ n-d-1 ∧
      i.val ≤ j.val+d+1 ∧ j.val ≤ i.val+d+1 := by
  by_cases h₁ : i.val < d+1
  · refine ⟨⟨d+1,by omega⟩,?_⟩
    dsimp
    omega
  · by_cases h₂ : n-d-1 < i.val
    · refine ⟨⟨n-d-1,by omega⟩,?_⟩
      have hi := i.isLt
      dsimp
      omega
    · exact ⟨i,by omega⟩

theorem exists_openPath_regular_of_small_scores {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d : ℕ, ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ n, 2*d+2 ≤ n → ∀ (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) (t : ℝ),
      0 ≤ t → t ≤ 1-δ → (∀ j, 0 ≤ q j ∧ q j ≤ 1-δ) →
      (∀ j, j≠Fin.last n → q j=t) → (∀ e, |openPathEdgeScore q y e| ≤ ε) →
      (∀ e, |y e| ≤ Real.log 20) ∧ (∀ j, c ≤ openPathVertexMargin q y j) := by
  let τ : ℝ := 14/(14+δ/1000)
  let K : ℝ := Real.log 20
  have hK : 0 < K := Real.log_pos (by norm_num)
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ₁ : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (div_pos (show 0 < δ/4 by positivity) hK) hτ₁
  have hTail : K*τ^d ≤ δ/4 := by
    have h := (lt_div_iff₀ hK).mp hd
    rw [mul_comm]
    exact h.le
  let c : ℝ := δ/2*(1/2400:ℝ)^(d+1)
  let ε : ℝ := min (1/4) (min (δ^2/4000) c)
  have hc : 0 < c := by dsimp [c]; positivity
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) hc)
  refine ⟨d,ε,c,hε,hc,?_⟩
  intro n hn q y t ht₀ ht₁ hq hq' hs
  have hq₁ (j : Fin (n+1)) : q j ≤ 1 := (hq j).2.trans (by linarith)
  have hε₁ : ε ≤ 1/4 := min_le_left _ _
  have hy := openPath_abs_increment_le_logTwenty q y (fun j ↦ (hq j).1) hq₁
    (fun e ↦ (hs e).trans hε₁)
  refine ⟨hy,fun i ↦ ?_⟩
  have hIncrements := openPath_increment_le_of_scores q y hδ ht₀ ht₁ (fun j ↦ (hq j).1) hq₁ hq'
    hε.le hε₁ hs
  have hThreshold : (1000/δ)*ε ≤ δ/4 := by
    have hε₂ : ε ≤ δ^2/4000 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hδ).mpr
    linarith
  have hSmall (e : Fin n) (he : d ≤ pathBondDepth e) : |y e| ≤ δ/4 := by
    refine (hIncrements e).trans (max_le hThreshold ?_)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ₀ hτ₁.le he) hK.le).trans hTail
  obtain ⟨j,hj₀,hj₁,hi₀,hi₁⟩ := exists_near_pathScoreCore hn i
  let e : Fin n := ⟨j.val-1,by omega⟩
  let f : Fin n := ⟨j.val,by omega⟩
  have he : e.succ=j := Fin.ext (by simp only [e,Fin.val_succ,Fin.val_castSucc]; omega)
  have hf : f.castSucc=j := Fin.ext rfl
  have hDepthE : d ≤ pathBondDepth e := by unfold pathBondDepth; dsimp [e]; omega
  have hDepthF : d ≤ pathBondDepth f := by unfold pathBondDepth; dsimp [f]; omega
  have hM : δ/2 ≤ openPathVertexMargin q y j := by
    rw [← he]
    exact openPathVertexMargin_of_small_incident_increments q y hδ hδ' e f (he.trans hf.symm)
      ((hq _).2) (hSmall _ hDepthE) (hSmall _ hDepthF)
  have hC (e : Fin n) : |openPathEdgeScore q y e| ≤ c :=
    (hs e).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact openPathVertexMargin_propagate q y hy j (by positivity) hM (d+1) hC i
    (by omega) (by omega)

end NHBandPoisson
