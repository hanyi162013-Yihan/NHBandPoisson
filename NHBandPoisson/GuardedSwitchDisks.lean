module

public import NHBandPoisson.GuardedSwitchInsertion

/-! Small disks around three consecutive sites give a positive-area
family of guarded insertions. A larger empty disk keeps all other
points from interfering with the change of switch count. -/

@[expose] public section

open Metric Set

namespace NHBandPoisson

private theorem dist_real_bounds_of_mem_ball {z : ℂ} {s : ℝ}
    (hz : z ∈ ball (s : ℂ) (1/8)) (t : ℝ) :
    dist z (t : ℂ) < |s-t| + 1/8 ∧ |s-t| < dist z (t : ℂ) + 1/8 := by
  have h := (abs_le.mp (abs_dist_sub_le z (s : ℂ) (t : ℂ)))
  have hST : dist (s : ℂ) (t : ℂ) = |s-t| :=
    (Complex.isometry_ofReal.dist_eq s t).trans (Real.dist_eq s t)
  rw [hST] at h
  have hZ := mem_ball.mp hz
  constructor <;> linarith [h.1,h.2]

theorem ncard_nearestTieTimes_insert_eq_add_one_of_disks {I : Type*} (x : I → ℂ)
    {l r : I} {u : ℂ} {c p q : ℝ} (hp : p < c-2) (hq : c+2 < q)
    (hl : x l ∈ ball ((c-1 : ℝ) : ℂ) (1/8))
    (hu : u ∈ ball (c : ℂ) (1/8))
    (hr : x r ∈ ball ((c+1 : ℝ) : ℂ) (1/8))
    (hFar : ∀ k, k ≠ l → k ≠ r → x k ∉ ball (c : ℂ) 8)
    (hFin : (nearestTieTimes x ∩ Ioo p q).Finite) :
    (nearestTieTimes (fun k : Option I ↦ k.elim u x) ∩ Ioo p q).ncard =
      (nearestTieTimes x ∩ Ioo p q).ncard + 1 := by
  apply ncard_nearestTieTimes_insert_eq_add_one_of_guards x
    (m:=c) (l:=l) (r:=r) (by linarith) (by linarith) hp hq _ _ _ _ hFin
  · have h₁ := (dist_real_bounds_of_mem_ball hl (c-2)).1
    have h₂ := dist_real_bounds_of_mem_ball hu (c-2)
    have h₃ := (dist_real_bounds_of_mem_ball hr (c-2)).2
    rw [show c-1-(c-2) = 1 by ring, abs_one] at h₁
    rw [show c-(c-2) = 2 by ring, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at h₂
    rw [show c+1-(c-2) = 3 by ring, abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))] at h₃
    constructor <;> linarith [h₂.1,h₂.2]
  · have h₁ := (dist_real_bounds_of_mem_ball hl c).2
    have h₂ := (dist_real_bounds_of_mem_ball hu c).1
    have h₃ := (dist_real_bounds_of_mem_ball hr c).2
    rw [show c-1-c = -1 by ring, abs_neg,abs_one] at h₁
    rw [sub_self,abs_zero] at h₂
    rw [show c+1-c = 1 by ring, abs_one] at h₃
    constructor <;> linarith
  · have h₁ := (dist_real_bounds_of_mem_ball hl (c+2)).2
    have h₂ := dist_real_bounds_of_mem_ball hu (c+2)
    have h₃ := (dist_real_bounds_of_mem_ball hr (c+2)).1
    rw [show c-1-(c+2) = -3 by ring, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))] at h₁
    rw [show c-(c+2) = -2 by ring, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at h₂
    rw [show c+1-(c+2) = -1 by ring, abs_neg,abs_one] at h₃
    constructor <;> linarith [h₂.1,h₂.2]
  · intro t ht k hkl hkr
    have h₁ := (dist_real_bounds_of_mem_ball hl t).1
    have hBound₁ : |c-1-t| ≤ 3 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hBound₂ : |t-c| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h₂ := dist_triangle (x k) (t : ℂ) (c : ℂ)
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq] at h₂
    have h₃ : 8 ≤ dist (x k) (c : ℂ) := le_of_not_gt (fun h ↦ hFar k hkl hkr (mem_ball.mpr h))
    linarith

end NHBandPoisson
