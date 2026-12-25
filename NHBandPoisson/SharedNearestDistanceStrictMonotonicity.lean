module

public import NHBandPoisson.SharedNearestDiskArea
public import NHBandPoisson.PoissonSharedNearestPositionLaw

/-! At a larger separation the competitor union grows strictly for
a positive-area set of candidate positions. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem sharedNearestDiskUnion_subset_of_real_le {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (z : ℂ) :
    ball 0 (dist z (0 : ℂ)) ∪ ball (r : ℂ) (dist z (r : ℂ)) ⊆
      ball 0 (dist z (0 : ℂ)) ∪ ball (s : ℂ) (dist z (s : ℂ)) := by
  intro w hw
  rcases eq_or_lt_of_le hrs with he | hlt
  · simpa only [← he] using hw
  by_contra hNo
  have h0 : dist z (0 : ℂ) ≤ dist w (0 : ℂ) := le_of_not_gt (fun h ↦ hNo (Or.inl h))
  have hs : dist z (s : ℂ) ≤ dist w (s : ℂ) := le_of_not_gt (fun h ↦ hNo (Or.inr h))
  have hrw : dist w (r : ℂ) < dist z (r : ℂ) := hw.resolve_left (fun h ↦ hNo (Or.inl h))
  have hSq₀ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr h0
  have hSqS := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hs
  have hSqR := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hrw
  have hAffine := dist_sq_difference_affine_on_real_line w z r s
  have hPos : 0 ≤ (s-r) * (dist w (0 : ℂ)^2 - dist z (0 : ℂ)^2) +
      r * (dist w (s : ℂ)^2 - dist z (s : ℂ)^2) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hSq₀)) (mul_nonneg hr (sub_nonneg.mpr hSqS))
  rw [← hAffine] at hPos
  exact (mul_neg_of_pos_of_neg (hr.trans_lt hlt) (sub_neg.mpr hSqR)).not_ge hPos

theorem sharedNearestDensity_strict_at_small_candidate {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    {z : ℂ} (hz : z ∈ ball 0 ((s-r)/4)) :
    sharedNearestDensity 0 (s : ℂ) z < sharedNearestDensity 0 (r : ℂ) z := by
  let δ := (s-r)/4
  let x : ℂ := ((r+s : ℝ) : ℂ)
  let V := ball 0 (dist z (0 : ℂ)) ∪ ball (r : ℂ) (dist z (r : ℂ))
  let W := ball 0 (dist z (0 : ℂ)) ∪ ball (s : ℂ) (dist z (s : ℂ))
  let U := ball x δ
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrs) (by norm_num)
  have hS : 0 < s := hr.trans_lt hrs
  have hV : V ⊆ W := sharedNearestDiskUnion_subset_of_real_le hr hrs.le z
  have hBounds : ∀ w ∈ U, w ∈ W ∧ w ∉ V := by
    intro w hw
    have hDist (p q : ℝ) : dist (p : ℂ) (q : ℂ) = |p-q| := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hxS : dist x (s : ℂ) = r := by
      rw [show x = ((r+s : ℝ) : ℂ) from rfl, hDist, add_sub_cancel_right, abs_of_nonneg hr]
    have hxR : dist x (r : ℂ) = s := by
      rw [show x = ((r+s : ℝ) : ℂ) from rfl, hDist, add_sub_cancel_left, abs_of_nonneg hS.le]
    have hx₀ : dist x (0 : ℂ) = r+s := by
      rw [show x = ((r+s : ℝ) : ℂ) from rfl, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (add_nonneg hr hS.le)]
    have hs₀ : dist (0 : ℂ) (s : ℂ) = s := by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hS.le]
    have hr₀ : dist (0 : ℂ) (r : ℂ) = r := by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]
    have hWδ : dist w x < δ := mem_ball.mp hw
    have hZδ : dist z (0 : ℂ) < δ := mem_ball.mp hz
    have hW_s : dist w (s : ℂ) < dist z (s : ℂ) := by
      have hW := dist_triangle w x (s : ℂ)
      have hZ := dist_triangle (0 : ℂ) z (s : ℂ)
      rw [hxS] at hW
      rw [hs₀, dist_comm (0 : ℂ) z] at hZ
      dsimp only [δ] at hWδ hZδ
      linarith only [hW, hZ, hWδ, hZδ, hrs]
    have hW_r : dist z (r : ℂ) ≤ dist w (r : ℂ) := by
      have hW := dist_triangle x w (r : ℂ)
      have hZ := dist_triangle z (0 : ℂ) (r : ℂ)
      rw [hxR, dist_comm x w] at hW
      rw [hr₀] at hZ
      dsimp only [δ] at hWδ hZδ
      linarith only [hW, hZ, hWδ, hZδ, hrs]
    have hW₀ : dist z (0 : ℂ) ≤ dist w (0 : ℂ) := by
      have hW := dist_triangle x w (0 : ℂ)
      rw [hx₀, dist_comm x w] at hW
      dsimp only [δ] at hWδ hZδ
      linarith only [hW, hWδ, hZδ, hr, hS]
    exact ⟨Or.inr hW_s, fun h ↦ h.elim (fun hh ↦ hW₀.not_gt hh) (fun hh ↦ hW_r.not_gt hh)⟩
  have hUb : U ⊆ W := fun w hw ↦ (hBounds w hw).1
  have hDis : Disjoint V U := disjoint_left.mpr fun w hv hu ↦ (hBounds w hu).2 hv
  have hWb : Bornology.IsBounded W := isBounded_ball.union isBounded_ball
  have hVFin : volume V ≠ ∞ := (FinitePlanarPoisson.boundedWindow_volume_lt_top (isBounded_ball.union isBounded_ball)).ne
  have hArea := measureReal_mono (union_subset hV hUb) (FinitePlanarPoisson.boundedWindow_volume_lt_top hWb).ne
  rw [measureReal_union hDis measurableSet_ball hVFin measure_ball_lt_top.ne, volumeReal_complex_ball x hδ.le] at hArea
  have hLt : volume.real V < volume.real W := by linarith only [hArea, mul_pos Real.pi_pos (sq_pos_of_pos hδ)]
  exact Real.exp_lt_exp.mpr (neg_lt_neg hLt)

theorem nearestAtomDistanceProbability_strictAntiOn : StrictAntiOn nearestAtomDistanceProbability (Ici 0) := by
  intro r hr s _ hrs
  let f := sharedNearestDensity 0 (r : ℂ)
  let g := sharedNearestDensity 0 (s : ℂ)
  have hI : Integrable f volume := integrable_sharedNearestDensity _ _
  have hJ : Integrable g volume := integrable_sharedNearestDensity _ _
  have hNonneg (z : ℂ) : 0 ≤ f z - g z := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact measureReal_mono (sharedNearestDiskUnion_subset_of_real_le hr hrs.le z)
      (FinitePlanarPoisson.boundedWindow_volume_lt_top (isBounded_ball.union isBounded_ball)).ne
  have hSub : ball (0 : ℂ) ((s-r)/4) ⊆ Function.support (fun z ↦ f z - g z) := by
    intro z hz
    exact (sub_pos.mpr (sharedNearestDensity_strict_at_small_candidate hr hrs hz)).ne'
  have hPos : 0 < volume (Function.support (fun z ↦ f z - g z)) :=
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by linarith only [hrs])⟩).trans_le (measure_mono hSub)
  have h := (integral_pos_iff_support_of_nonneg hNonneg (hI.sub hJ)).mpr hPos
  rw [integral_sub hI hJ] at h
  rw [nearestAtomDistanceProbability_eq_integral, nearestAtomDistanceProbability_eq_integral]
  exact sub_pos.mp h

end NHBandPoisson.PlanarPoissonSample
