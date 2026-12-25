module

public import NHBandPoisson.CrossoverRankOnePalmProfile

/-! The peak of the rank-one Palm drift has a linear drop in circular
distance when the two marks are macroscopically separated. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverCircularForward (p u : ℝ) : ℝ :=
  if p ≤ u then u-p else 1+u-p

theorem crossoverCircularForward_nonneg {p u : ℝ} (hp : p≤1) (hu : 0≤u) :
    0≤crossoverCircularForward p u := by
  unfold crossoverCircularForward
  split <;> linarith

theorem crossoverCircularForward_le_one {p u : ℝ} (hp : 0≤p) (hu : u≤1) :
    crossoverCircularForward p u≤1 := by
  unfold crossoverCircularForward
  split <;> linarith

/-- Moving the first mark to time zero gives the triangular drift with
outward slopes determined by the forward distance to the second mark. -/
theorem crossoverBridgeDrift_sub_peak (T : ℝ) (p q u : unitInterval) :
    crossoverBridgeDrift T p q u - crossoverBridgeDrift T p q p =
      -T * unitIntervalBridgeCovarianceKernel
        (crossoverCircularForward p u) (crossoverCircularForward p q) := by
  change T*(unitIntervalBridgeCovarianceKernel u p-unitIntervalBridgeCovarianceKernel u q) -
    T*(unitIntervalBridgeCovarianceKernel p p-unitIntervalBridgeCovarianceKernel p q) = _
  simp only [unitIntervalBridgeCovarianceKernel,crossoverCircularForward,min_self]
  have hq₀ : 0≤(q:ℝ) := q.property.1
  have hq₁ : (q:ℝ)≤1 := q.property.2
  have hu₀ : 0≤(u:ℝ) := u.property.1
  have hu₁ : (u:ℝ)≤1 := u.property.2
  rw [min_comm (u:ℝ) (p:ℝ)]
  simp only [min_def]
  by_cases hup : (p:ℝ)≤u <;> by_cases hqp : (p:ℝ)≤q <;> by_cases huq : (u:ℝ)≤q <;>
    simp only [hup,hqp,huq,ite_true,ite_false] <;> split <;>
    try (first | ring1 | exfalso; linarith)
  have hu : (u:ℝ)=0 := by linarith
  have hq : (q:ℝ)=1 := by linarith
  rw [hu,hq]
  ring

theorem crossover_PalmDrift_drop_of_middle_mark {T x s : ℝ} (hT : 0≤T)
    (hx₀ : 0≤x) (hx₁ : x≤1) (hs₀ : 1/4≤s) (hs₁ : s≤3/4) :
    -T*unitIntervalBridgeCovarianceKernel x s ≤ -(T/4)*min x (1-x) := by
  have h : min x (1-x)/4≤unitIntervalBridgeCovarianceKernel x s := by
    unfold unitIntervalBridgeCovarianceKernel
    by_cases hx : x≤s
    · rw [min_eq_left hx]
      have h₁ : min x (1-x)≤x := min_le_left _ _
      have h₂ := mul_nonneg hx₀ (show 0≤3/4-s by linarith)
      nlinarith
    · rw [min_eq_right (le_of_not_ge hx)]
      have h₁ : min x (1-x)≤1-x := min_le_right _ _
      have h₂ := mul_nonneg (show 0≤1-x by linarith) (show 0≤s-1/4 by linarith)
      nlinarith
  calc
    _ ≤ -T*(min x (1-x)/4) := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hT)
    _ = _ := by ring

theorem crossover_PalmDrift_lower_near_mark {T x s : ℝ} (hT : 0≤T) (hx : 0≤x) (hs : 0≤s) :
    -T*x≤-T*unitIntervalBridgeCovarianceKernel x s := by
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hT)
  unfold unitIntervalBridgeCovarianceKernel
  linarith [min_le_left x s,mul_nonneg hx hs]

end NHBandPoisson
