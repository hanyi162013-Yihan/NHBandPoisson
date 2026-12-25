module

public import NHBandPoisson.FiniteNearestTieTimes

/-! A positive spatial scaling multiplies each real nearest-tie time
by the same scalar. -/

@[expose] public section

open Filter Function Metric Set

namespace NHBandPoisson

theorem dist_positiveScale_realCenter (x : ℂ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    dist ((c:ℂ)*x) ((c*t:ℝ):ℂ) = c*dist x (t:ℂ) := by
  rw [dist_eq_norm,dist_eq_norm,Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hc.le]

theorem mem_nearestTieTimes_positiveScale_iff {I : Type*} (x : I → ℂ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c*t ∈ nearestTieTimes (fun i ↦ (c:ℂ)*x i) ↔ t ∈ nearestTieTimes x := by
  constructor
  · rintro ⟨i,j,hij,hMin,hEq⟩
    refine ⟨i,j,hij,fun k ↦ ?_,?_⟩
    · have hk := hMin k
      change dist ((c:ℂ)*x i) ((c*t:ℝ):ℂ) ≤ dist ((c:ℂ)*x k) ((c*t:ℝ):ℂ) at hk
      rw [dist_positiveScale_realCenter _ hc,dist_positiveScale_realCenter _ hc] at hk
      exact le_of_mul_le_mul_left hk hc
    · change dist ((c:ℂ)*x i) ((c*t:ℝ):ℂ) = dist ((c:ℂ)*x j) ((c*t:ℝ):ℂ) at hEq
      rw [dist_positiveScale_realCenter _ hc,dist_positiveScale_realCenter _ hc] at hEq
      exact mul_left_cancel₀ hc.ne' hEq
  · rintro ⟨i,j,hij,hMin,hEq⟩
    refine ⟨i,j,hij,fun k ↦ ?_,?_⟩
    · change dist ((c:ℂ)*x i) ((c*t:ℝ):ℂ) ≤ dist ((c:ℂ)*x k) ((c*t:ℝ):ℂ)
      rw [dist_positiveScale_realCenter _ hc,dist_positiveScale_realCenter _ hc]
      exact mul_le_mul_of_nonneg_left (hMin k) hc.le
    · change dist ((c:ℂ)*x i) ((c*t:ℝ):ℂ) = dist ((c:ℂ)*x j) ((c*t:ℝ):ℂ)
      rw [dist_positiveScale_realCenter _ hc,dist_positiveScale_realCenter _ hc,hEq]

theorem nearestTieTimes_positiveScale_inter_Ioo {I : Type*} (x : I → ℂ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    nearestTieTimes (fun i ↦ (c:ℂ)*x i) ∩ Ioo 0 (c*r) =
      (fun t : ℝ ↦ c*t) '' (nearestTieTimes x ∩ Ioo 0 r) := by
  ext s
  constructor
  · rintro ⟨hTie,hS⟩
    have he : c*(s/c) = s := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
    refine ⟨s/c,⟨(mem_nearestTieTimes_positiveScale_iff x hc _).mp (he.symm ▸ hTie),?_⟩,he⟩
    exact ⟨div_pos hS.1 hc,(div_lt_iff₀ hc).mpr (by rw [mul_comm r]; exact hS.2)⟩
  · rintro ⟨t,⟨hTie,hT⟩,rfl⟩
    exact ⟨(mem_nearestTieTimes_positiveScale_iff x hc t).mpr hTie,
      ⟨mul_pos hc hT.1,mul_lt_mul_of_pos_left hT.2 hc⟩⟩

end NHBandPoisson
