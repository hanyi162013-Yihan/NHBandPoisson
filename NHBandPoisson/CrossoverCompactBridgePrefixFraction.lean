module

public import NHBandPoisson.CrossoverGaussianBlockGrid

/-! Fixed prefix fractions determine the limiting return duration,
and can include any fixed strictly interior observation grid. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem exists_crossoverCompactBridgePrefixFraction
    {T b : ℝ} (hT : 0<T) (hb : 0<b) (u : unitInterval) (hu : (u:ℝ)<1) :
    ∃ θ : unitInterval,1/3<(θ:ℝ) ∧ (θ:ℝ)<1 ∧ u≤θ ∧ Real.sqrt ((1-(θ:ℝ))*T)<b := by
  let a := min ((1-(u:ℝ))/2) (min (1/4) (b^2/(2*T)))
  have ha : 0<a := lt_min (half_pos (sub_pos.mpr hu))
    (lt_min (by norm_num) (div_pos (sq_pos_of_pos hb) (by positivity)))
  have ha₁ : a≤1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hau : a≤(1-(u:ℝ))/2 := min_le_left _ _
  let θ : unitInterval := ⟨1-a,by linarith only [ha₁],by linarith only [ha]⟩
  refine ⟨θ,by change 1/3<1-a; linarith only [ha₁],
    by change 1-a<1; linarith only [ha],?_,?_⟩
  · change (u:ℝ)≤1-a
    linarith only [hau,hu]
  · change Real.sqrt ((1-(1-a))*T)<b
    rw [sub_sub_cancel]
    have h := (min_le_right ((1-(u:ℝ))/2) _).trans (min_le_right (1/4) (b^2/(2*T)))
    have hMul := (le_div_iff₀ (show 0<2*T by positivity)).mp h
    have hLt : a*T<b^2 := by nlinarith only [hMul,sq_pos_of_pos hb]
    have hs := Real.sqrt_lt_sqrt (mul_nonneg ha.le hT.le) hLt
    rwa [Real.sqrt_sq hb.le] at hs

set_option maxHeartbeats 12000000 in
theorem crossoverCompactBridgePrefixCounts
    (L : ℕ→ℕ) (hPos : ∀ n,0<L n) (hL : Tendsto L atTop atTop)
    (θ : unitInterval) (hθ : 0<(θ:ℝ)) (hθ₁ : (θ:ℝ)<1)
    (t : ℕ→ℝ) {T : ℝ} (hT : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T)) :
    let m n := crossoverBlockGridIndex (L n) 1 θ
    (∀ n,m n<L n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n ↦ (m n:ℝ)/(L n:ℝ)) atTop (𝓝 (θ:ℝ)) ∧
      Tendsto (fun n ↦ ((L n-m n:ℕ):ℝ)*t n) atTop (𝓝 ((1-(θ:ℝ))*T)) := by
  intro m
  have hFloor (n : ℕ) : m n=⌊(L n:ℝ)*(θ:ℝ)⌋₊ := by simp only [m,crossoverBlockGridIndex,Nat.cast_one,div_one]
  have hPos₁ (n : ℕ) : 0<(L n:ℝ) := Nat.cast_pos.mpr (hPos n)
  have hm (n : ℕ) : m n<L n := by
    have h₁ : (m n:ℝ)≤(L n:ℝ)*(θ:ℝ) := by
      rw [hFloor]
      exact Nat.floor_le (mul_nonneg (hPos₁ n).le hθ.le)
    have h₂ : (L n:ℝ)*(θ:ℝ)<L n := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hθ₁ (hPos₁ n)
    exact_mod_cast h₁.trans_lt h₂
  have hM : Tendsto m atTop atTop := by
    have hLC : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
    apply tendsto_atTop.mpr
    intro i
    filter_upwards [hLC.eventually_ge_atTop ((i:ℝ)/(θ:ℝ))] with n hn
    rw [hFloor]
    exact Nat.le_floor ((div_le_iff₀ hθ).mp hn)
  have hFrac : Tendsto (fun n ↦ (m n:ℝ)/(L n:ℝ)) atTop (𝓝 (θ:ℝ)) := by
    simpa only [Nat.cast_one,div_one] using tendsto_crossoverBlockGridIndex_div_length Nat.one_pos θ L hL
  refine ⟨hm,hM,hFrac,?_⟩
  refine ((hFrac.const_sub 1).mul hT).congr fun n ↦ ?_
  rw [Nat.cast_sub (hm n).le,← mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (hPos₁ n).ne']

end NHBandPoisson
