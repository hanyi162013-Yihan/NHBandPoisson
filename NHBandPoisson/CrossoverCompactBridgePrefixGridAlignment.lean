module

public import NHBandPoisson.CrossoverGaussianBlockGrid

/-! Rounding an observation on the retained prefix delays it by at
most one lattice step. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverCompactPrefixGridTime (θ s : unitInterval) (hθ : 0<(θ:ℝ)) (hs : s≤θ) : unitInterval :=
  ⟨(s:ℝ)/(θ:ℝ),div_nonneg s.property.1 hθ.le,(div_le_one₀ hθ).mpr hs⟩

set_option maxHeartbeats 12000000 in
theorem crossoverCompactPrefixGrid_alignment (L : ℕ) (θ s : unitInterval)
    (hθ : 0<(θ:ℝ)) (hs : s≤θ) :
    let m := crossoverBlockGridIndex L 1 θ
    let a := crossoverBlockGridIndex m 1 (crossoverCompactPrefixGridTime θ s hθ hs)
    let b := crossoverBlockGridIndex L 1 s
    a≤b ∧ b≤a+1 := by
  intro m a b
  let u := (s:ℝ)/(θ:ℝ)
  have hu₀ : 0≤u := div_nonneg s.property.1 hθ.le
  have hu₁ : u≤1 := (div_le_one₀ hθ).mpr hs
  have hm : m=⌊(L:ℝ)*(θ:ℝ)⌋₊ := by simp only [m,crossoverBlockGridIndex,Nat.cast_one,div_one]
  have ha : a=⌊(m:ℝ)*u⌋₊ := by
    simp only [a,crossoverBlockGridIndex,Nat.cast_one,div_one,crossoverCompactPrefixGridTime,u]
  have hb : b=⌊(L:ℝ)*(s:ℝ)⌋₊ := by simp only [b,crossoverBlockGridIndex,Nat.cast_one,div_one]
  have hm₁ : (m:ℝ)≤(L:ℝ)*(θ:ℝ) := by rw [hm]; exact Nat.floor_le (by positivity)
  have hm₂ : (L:ℝ)*(θ:ℝ)<(m:ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have he : (L:ℝ)*(s:ℝ)=((L:ℝ)*(θ:ℝ))*u := by
    unfold u
    field_simp
  have hl : (m:ℝ)*u≤(L:ℝ)*(s:ℝ) := by rw [he]; exact mul_le_mul_of_nonneg_right hm₁ hu₀
  have hr : (L:ℝ)*(s:ℝ)<(m:ℝ)*u+1 := by
    have hZ : (L:ℝ)*(s:ℝ)-(m:ℝ)*u≤(L:ℝ)*(θ:ℝ)-(m:ℝ) := by
      rw [he,← sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hm₁) hu₁
    linarith only [hZ,hm₂]
  refine ⟨by rw [ha,hb]; exact Nat.floor_mono hl,?_⟩
  have hb₀ : (b:ℝ)≤(L:ℝ)*(s:ℝ) := by
    rw [hb]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.property.1)
  have ha₀ : (m:ℝ)*u<(a:ℝ)+1 := by rw [ha]; exact Nat.lt_floor_add_one _
  have hGap : (b:ℝ)<(a:ℝ)+2 := by linarith only [hb₀,ha₀,hr]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hGap)

end NHBandPoisson
