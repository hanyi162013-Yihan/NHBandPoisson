module

public import NHBandPoisson.PoissonNearestTiePrefix
public import NHBandPoisson.FiniteNearestTieGrid
public import NHBandPoisson.PoissonSegmentSwitchInteger

/-! The mean geometric count on every bounded real interval is its
length times the sharp switching intensity. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem dist_shift_to_real_center (u : ℂ) (a t : ℝ) :
    dist (u-(a : ℂ)) (t : ℂ) = dist u ((a+t : ℝ) : ℂ) := by
  rw [dist_eq_norm,dist_eq_norm,Complex.ofReal_add,sub_add_eq_sub_sub]

theorem nearestTieTimes_realInterval_eq_image_shift
    {I : Type*} (x : I → ℂ) (a b : ℝ) :
    nearestTieTimes x ∩ Ioo a b =
      (fun t : ℝ ↦ a+t) '' (nearestTieTimes (fun i ↦ x i-(a : ℂ)) ∩ Ioo 0 (b-a)) := by
  ext t
  constructor
  · rintro ⟨⟨i,j,hNe,hMin,hTie⟩,ht⟩
    have he : a+(t-a) = t := by ring
    refine ⟨t-a,⟨⟨i,j,hNe,?_,?_⟩,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,he⟩
    · intro k
      simpa only [dist_shift_to_real_center,he] using hMin k
    · simpa only [dist_shift_to_real_center,he] using hTie
  · rintro ⟨u,⟨⟨i,j,hNe,hMin,hTie⟩,hu⟩,rfl⟩
    refine ⟨⟨i,j,hNe,?_,?_⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
    · intro k
      simpa only [dist_shift_to_real_center] using hMin k
    · simpa only [dist_shift_to_real_center] using hTie

namespace PlanarPoissonSample

set_option maxHeartbeats 16000000 in
theorem ae_eventually_dyadicNearestSwitchCount_eq_ncard_nearestTieTimes_realInterval {a b : ℝ} (hab : a < b) :
    ∀ᵐ p ∂law, ∀ᶠ n in atTop,
      dyadicNearestSwitchCount (a : ℂ) (b : ℂ) n p =
        (nearestTieTimes (radialSpectralPoint p) ∩ Ioo a b).ncard := by
  let r := b-a
  have hr : 0 < r := sub_pos.mpr hab
  let t (n j : ℕ) := ((j : ℝ)/(2 : ℝ)^n)*r
  let c (n j : ℕ) := dyadicSegmentCenter (a : ℂ) (b : ℂ) n j
  have hC (n j : ℕ) : c n j = ((a+t n j : ℝ) : ℂ) := by
    simp [c,t,r,dyadicSegmentCenter,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
  have hZero (n : ℕ) : t n 0 = 0 := by simp [t]
  have hEnd (n : ℕ) : t n (2^n) = r := by
    unfold t
    rw [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity),one_mul]
  have hMono (n : ℕ) : StrictMono (t n) := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)) hr
  have ht (n j : ℕ) (hj : j ≤ 2^n) : t n j ∈ Icc 0 r := by
    rw [← hZero n, ← hEnd n]
    exact ⟨(hMono n).monotone (Nat.zero_le j),(hMono n).monotone hj⟩
  have hMesh (n j : ℕ) : t n (j+1)-t n j = r/(2 : ℝ)^n := by
    simp only [t, Nat.cast_add,Nat.cast_one]
    ring
  have hMeshZero : Tendsto (fun n : ℕ ↦ r/(2 : ℝ)^n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [inv_pow,div_eq_mul_inv,mul_zero] using h.const_mul r
  have hGrid : ∀ᵐ p ∂law, ∀ n j : ℕ,
      Injective (fun k ↦ dist (radialSpectralPoint p k) (c n j)) ∧
      Tendsto (fun k ↦ dist (radialSpectralPoint p k) (c n j)) atTop atTop :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦
      (ae_distinct_radialSpectralPoint_distances (c n j)).and (ae_tendsto_radialSpectralPoint_dist_atTop (c n j))
  filter_upwards [ae_tendsto_radialSpectralPoint_dist_atTop (a : ℂ),
    ae_distinct_radialSpectralPoint_distances (a : ℂ),hGrid] with p hEscape hInj hGrid
  let R := radialSpectralPoint p
  let X (i : ℕ) := R i-(a : ℂ)
  have hOrig (i : ℕ) : dist (X i) 0 = dist (R i) (a : ℂ) := by simp [X,dist_eq_norm]
  have hDist (n j i : ℕ) : dist (X i) (t n j : ℂ) = dist (R i) (c n j) := by
    rw [hC]
    exact dist_shift_to_real_center _ _ _
  have hFar₀ : ∀ᶠ j in atTop, ‖X 0‖+2*r < ‖X j‖ := by
    simpa only [dist_eq_norm,X,R] using hEscape.eventually (eventually_gt_atTop (‖X 0‖+2*r))
  obtain ⟨N,hFar₀⟩ := eventually_atTop.mp hFar₀
  let m := N+1
  have hm : 0 < m := Nat.succ_pos _
  have hFar (s : ℝ) (hs : s ∈ Icc 0 r) (i : ℕ) (hi : m ≤ i) :
      dist (X 0) (s : ℂ) < dist (X i) (s : ℂ) :=
    dist_lt_of_norm_gap_on_segment hs (hFar₀ i (by omega))
  let Y (i : Fin m) := X i.val
  have hX : Injective X := by
    intro i j h
    apply hInj
    change dist (R i) (a : ℂ) = dist (R j) (a : ℂ)
    rw [← hOrig i,← hOrig j,h]
  have hY : Injective Y := hX.comp Fin.val_injective
  have hYD : Injective (fun i : Fin m ↦ dist (Y i) (0 : ℂ)) := by
    intro i j h
    apply Fin.val_injective
    apply hInj
    simpa only [Y, hOrig] using h
  have hTie : (nearestTieTimes R ∩ Ioo a b).ncard = (nearestTieTimes Y ∩ Ioo 0 r).ncard := by
    rw [nearestTieTimes_realInterval_eq_image_shift R a b,
      ncard_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
    exact congrArg ncard (nearestTieTimes_inter_Ioo_eq_radialPrefix X m hm r hFar)
  obtain ⟨ε,hε,hSep⟩ := exists_separation_of_finite_real_set
    ((nearestTieTimes_finite_of_injective Y hYD).inter_of_left (Ioo 0 r))
  filter_upwards [hMeshZero.eventually (gt_mem_nhds hε)] with n hSmall
  let k (j : ℕ) := escapingSequenceRankLabel (fun l ↦ dist (R l) (c n j)) 0
  let w (j : ℕ) : Fin m := ⟨k j % m,Nat.mod_lt _ hm⟩
  have hSelect (j : ℕ) : nearestAtomAt (c n j) p = R (k j) := nearestAtomAt_eq_radialSpectralPoint_label _ _
  have hR : Injective R := fun _ _ he ↦ hInj (congrArg (fun z : ℂ ↦ dist z (a : ℂ)) he)
  have hk (j : ℕ) (hj : j ≤ 2^n) : k j < m := by
    by_contra! hkM
    have hNe : k j ≠ 0 := by omega
    have hNe' : nearestAtomAt (c n j) p ≠ R 0 := by rw [hSelect]; exact fun he ↦ hNe (hR he)
    have h := dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (c n j) p (hGrid n j).1 (hGrid n j).2 0 hNe'
    rw [hSelect, ← hDist n j (k j)] at h
    change dist (X (k j)) (t n j : ℂ) < dist (R 0) (c n j) at h
    rw [← hDist n j 0] at h
    exact (hFar (t n j) (ht n j hj) (k j) hkM).not_ge h.le
  have hw (j : ℕ) (hj : j ≤ 2^n) : Y (w j) = nearestAtomAt (c n j) p-(a : ℂ) := by
    change X (k j % m) = _
    rw [Nat.mod_eq_of_lt (hk j hj),hSelect]
  have hWin (j : ℕ) (hj : j ≤ 2^n) : strictNearestAt Y (w j) (t n j) := by
    intro i hi
    have hne : nearestAtomAt (c n j) p ≠ R i.val := by
      rw [hSelect]
      intro he
      apply hi
      apply Fin.ext
      change i.val = k j % m
      rw [Nat.mod_eq_of_lt (hk j hj),hR he]
    have h := dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (c n j) p (hGrid n j).1 (hGrid n j).2 i.val hne
    rw [hSelect,← hDist n j (k j)] at h
    change dist (X (k j)) (t n j : ℂ) < dist (R i.val) (c n j) at h
    rw [← hDist n j i.val] at h
    change dist (X (k j % m)) (t n j : ℂ) < dist (X i.val) (t n j : ℂ)
    rwa [Nat.mod_eq_of_lt (hk j hj)]
  have hSep' : ∀ u ∈ nearestTieTimes Y ∩ Ioo (t n 0) (t n (2^n)),
      ∀ v ∈ nearestTieTimes Y ∩ Ioo (t n 0) (t n (2^n)), u ≠ v → ε ≤ dist u v := by
    simpa only [hZero,hEnd] using hSep
  have hCount := gridNearestChanges_eq_ncard_nearestTieTimes Y hYD (t n) (hMono n) (2^n) w hWin
    (fun j _ ↦ by rw [hMesh]; exact hSmall) hSep'
  rw [hZero,hEnd,← hTie] at hCount
  rw [← hCount]
  unfold dyadicNearestSwitchCount
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he :
      nearestAtomAt (c n j) p = nearestAtomAt (c n (j+1)) p ↔ w j = w (j+1) := by
    constructor
    · intro h
      apply hY
      rw [hw j hj'.le,hw (j+1) hj',h]
    · intro h
      have h' := congrArg Y h
      rw [hw j hj'.le,hw (j+1) hj'] at h'
      exact sub_left_inj.mp h'
  change nearestSwitchIndicator (c n j) (c n (j+1)) p = _
  unfold nearestSwitchIndicator
  by_cases h : w j = w (j+1)
  · exact (ite_eq_right (not_not.mpr (he.mpr h))).trans (ite_eq_right (not_not.mpr h)).symm
  · exact (ite_eq_left (mt he.mp h)).trans (ite_eq_left h).symm

theorem ae_segmentNearestSwitchInteger_eq_ncard_nearestTieTimes_realInterval {a b : ℝ} (hab : a < b) :
    ∀ᵐ p ∂law, segmentNearestSwitchInteger (a : ℂ) (b : ℂ) p =
      (nearestTieTimes (radialSpectralPoint p) ∩ Ioo a b).ncard := by
  filter_upwards [ae_eventually_eq_segmentNearestSwitchInteger (a : ℂ) (b : ℂ),
    ae_eventually_dyadicNearestSwitchCount_eq_ncard_nearestTieTimes_realInterval hab] with p h₀ h₁
  obtain ⟨n,he₀,he₁⟩ := (h₀.and h₁).exists
  exact he₀.symm.trans he₁

theorem integral_ncard_nearestTieTimes_realInterval {a b : ℝ} (hab : a < b) :
    (∫ p, ((nearestTieTimes (radialSpectralPoint p) ∩ Ioo a b).ncard : ℝ) ∂law) =
      (4/Real.pi)*(b-a) := by
  rw [integral_congr_ae ((ae_segmentNearestSwitchInteger_eq_ncard_nearestTieTimes_realInterval hab).mono
    (fun _ h ↦ congrArg (fun n : ℕ ↦ (n : ℝ)) h.symm)),
    integral_segmentNearestSwitchInteger,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonpos (sub_nonpos.mpr hab.le)]
  ring

end PlanarPoissonSample

end NHBandPoisson
