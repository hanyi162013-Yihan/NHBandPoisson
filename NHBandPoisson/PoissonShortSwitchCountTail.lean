module

public import NHBandPoisson.PoissonSegmentSwitchTail
public import NHBandPoisson.PoissonRadialGapSmallSum
public import Mathlib.Order.Interval.Set.Nat

/-! Many switches on a short segment force many nearby radial arrivals.
The independent gaps give one power of the segment length per switch. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_segmentNearestSwitchInteger_ge_imp_radialNear {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ∀ᵐ p ∂law, m ≤ segmentNearestSwitchInteger 0 (r:ℂ) p →
      ‖radialSpectralPoint p m‖ ≤ ‖radialSpectralPoint p 0‖+2*r := by
  let c (n i : ℕ) := dyadicSegmentCenter 0 (r:ℂ) n i
  have hC {n i : ℕ} (hi : i ≤ 2^n) : ‖c n i‖ ≤ r := by
    have hFrac : (i:ℝ)/(2:ℝ)^n ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
    simp only [c,dyadicSegmentCenter,sub_zero,zero_add,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hr,Real.norm_of_nonneg (by positivity : 0 ≤ (i:ℝ)/(2:ℝ)^n)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hFrac hr
  have hRank : ∀ᵐ p ∂law, ∀ n i : ℕ,
      Injective (fun j ↦ dist (radialSpectralPoint p j) (c n i)) ∧
      Tendsto (fun j ↦ dist (radialSpectralPoint p j) (c n i)) atTop atTop :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
      (ae_distinct_radialSpectralPoint_distances (c n i)).and (ae_tendsto_radialSpectralPoint_dist_atTop (c n i))
  filter_upwards [hRank,ae_radialAreaArrival_strictMono,
    ae_eventually_eq_segmentNearestSwitchInteger 0 (r:ℂ),
    ae_dyadicNearestSwitchCount_succ_eq_card_winners 0 (r:ℂ)] with p hR hRad hStable hCard hm
  let x := radialSpectralPoint p
  have hOrd : StrictMono (fun j ↦ ‖x j‖) := by
    intro i j hij
    have h := hRad hij
    change Real.pi*‖x i‖^2 < Real.pi*‖x j‖^2 at h
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
      ((mul_lt_mul_iff_of_pos_left Real.pi_pos).mp h)
  by_contra! hFar
  obtain ⟨n,hn⟩ := hStable.exists
  let T := (Finset.range (2^n+1)).image (fun i ↦ nearestAtomAt (c n i) p)
  have hT : (↑T : Set ℂ) ⊆ x '' Iio m := by
    intro z hz
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (show z ∈ T from hz)
    have hi' : i ≤ 2^n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    let a := c n i
    have hDist : dist z a ≤ dist (x 0) a := by
      by_cases h : z = x 0
      · rw [h]
      · rw [← he]
        exact (dist_nearestAtomAt_lt_of_ne_radialSpectralPoint a p (hR n i).1 (hR n i).2 0 (he ▸ h)).le
    have hNorm : ‖z‖ ≤ ‖x 0‖+2*r := by
      have h₁ := dist_triangle z a (0:ℂ)
      have h₂ := dist_triangle (x 0) (0:ℂ) a
      simp only [dist_zero_right] at h₁
      simp only [dist_zero_right,dist_zero_left] at h₂
      exact by linarith [hC hi']
    rw [← he,nearestAtomAt_eq_radialSpectralPoint_label] at hNorm ⊢
    refine ⟨_,?_,rfl⟩
    exact mem_Iio.mpr (lt_of_not_ge fun h ↦ hFar.not_ge (hNorm.trans' (hOrd.monotone h)))
  have hN : T.card ≤ m := by
    have hL := ncard_le_ncard hT ((finite_Iio m).image _)
    rw [ncard_coe_finset] at hL
    exact hL.trans ((ncard_image_le (finite_Iio m)).trans_eq (ncard_Iio_nat m))
  have hEq : segmentNearestSwitchInteger 0 (r:ℂ) p + 1 = T.card := hn ▸ hCard n
  omega

theorem law_segmentNearestSwitchInteger_ge_le_short {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (m : ℕ) :
    law {p | m ≤ segmentNearestSwitchInteger 0 (r:ℂ) p} ≤
      ENNReal.ofReal (Real.exp 2*(4*Real.pi*r)^m) := by
  let c := 4*Real.pi*r
  have hc : 0 < c := by dsimp [c]; positivity
  refine (measure_mono_ae (t := {p | radialAreaArrival p m - radialAreaArrival p 0 ≤
      c*(radialAreaArrival p 0+2)}) ?_).trans (law_radialAreaArrival_sub_first_le_scaled hc m)
  filter_upwards [ae_segmentNearestSwitchInteger_ge_imp_radialNear hr.le m] with p hp hm
  let R := ‖radialSpectralPoint p 0‖
  let P := ‖radialSpectralPoint p m‖
  have hR : R ≤ radialAreaArrival p 0+1 := by
    change R ≤ Real.pi*R^2+1
    have hPi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith only [le_mul_of_one_le_left (sq_nonneg R) hPi,sq_nonneg (R-1/2)]
  change Real.pi*P^2-Real.pi*R^2 ≤ c*(radialAreaArrival p 0+2)
  calc
    _ = Real.pi*(P^2-R^2) := by ring
    _ ≤ Real.pi*((R+2*r)^2-R^2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) (hp hm) 2) _) Real.pi_pos.le
    _ = c*(R+r) := by dsimp [c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc.le

end NHBandPoisson.PlanarPoissonSample
