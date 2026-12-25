module

public import NHBandPoisson.UnfoldedRingDensityRate
public import NHBandPoisson.OpenShortPathSecondMoment

/-! Simultaneous finite control of the unfolded density and the
disk count discrepancies for the same short path partition. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1300000 in
theorem exists_poissonPartition_finite_controls {δ c C B : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hUpper : ReferenceRingDensityUpper δ C B)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) :
    ∃ A>0,∃ α>0,∃ a>0,∃ b>0,∀ {W L k h : ℕ} (P : OpenPathPartition L),
      0<W → 6≤L → 6≤k → 0<h → 2*h+2*h<L → 2*h≤k → P.minimumLength k → M≤2*h →
      a*(W:ℝ)*Real.log ((W*L:ℕ):ℝ)≤((h-1:ℕ):ℝ) →
      ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z → ∀ R≥0,
      let N : ℝ := ((W*L:ℕ):ℝ)
      let s := Real.sqrt (N*bulkMeanDensityLimit W z)
      let q := (W:ℝ)*(k:ℝ)/N
      let η := (A*(W:ℝ)^636*(Real.exp (-α*(L:ℝ)/W)+2*Real.exp (-α*(k:ℝ)/W))+
        (992*Real.exp 24/3)*C*(8/δ)*(R*Real.sqrt (q/c)))/c
      R*Real.sqrt (q/c)≤δ/16 →
        closedBall z (R/s)⊆bulk (δ/2) ∧
        (∀ w∈closedBall (0:ℂ) R, z+w/(s:ℂ)∈bulk (δ/2)) ∧
        (∀ w∈closedBall (0:ℂ) R,|unfoldedRingDensity W L z w-1|≤η) ∧
        (∀ (u : ℂ) (r : ℝ),0≤r → ‖u‖+r≤R →
          (∫ X : BandMatrix W L,|configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues X j-z)) u r-
            configurationDiskCount (P.unfoldedRingLeafEigenvalues s z X) u r| ∂matrixLaw W L)≤
            (8*C*Real.pi*r^2/c)*((h:ℝ)/(k:ℝ))+b*N^(-(3:ℝ))) := by
  obtain ⟨A,hA,α,hα,hDensity⟩ := exists_unfoldedRingDensity_rate_of_reference hδ hδ' hc hC
  obtain ⟨a₀,ha₀,b,hb,hCut⟩ := exists_unfoldedDisk_cut_comparison_length
    (D:=3) (R₀:=1) hδ hδ'.le (by norm_num) zero_lt_one hc hC
  let a := max a₀ B
  refine ⟨A,hA,α,hα,a,ha₀.trans_le (le_max_left _ _),b,hb,?_⟩
  intro W L k h P hW hL hk hh hhL hhk hP hM hlog z hz hν R hR N s q η hSmall
  have hL₀ : 0<L := (by decide : 0<6).trans_le hL
  have hk₀ : 0<k := (by decide : 0<6).trans_le hk
  have hN₀ : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL₀
  have hN₁ : 1≤N := by
    change (1:ℝ)≤((W*L:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hL₀)
  have hCoeff : 0≤(W:ℝ)*Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN₁)
  have hlog₀ : a₀*(W:ℝ)*Real.log ((L*W:ℕ):ℝ)≤((h-1:ℕ):ℝ) := by
    rw [Nat.mul_comm L W,mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left a₀ B) hCoeff).trans (by simpa only [mul_assoc] using hlog)
  have hlogW : Real.log (2*(W:ℝ))≤Real.log N := by
    apply Real.log_le_log (by positivity)
    change (2*(W:ℝ))≤((W*L:ℕ):ℝ)
    rw [Nat.cast_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((by decide : 2≤6).trans hL)) (Nat.cast_nonneg _)
  have hRef : B*(W:ℝ)*Real.log (2*(W:ℝ))≤(k:ℝ) := by
    calc
      _≤B*(W:ℝ)*Real.log N := mul_le_mul_of_nonneg_left hlogW (by positivity)
      _≤a*(W:ℝ)*Real.log N := by
        rw [mul_assoc B,mul_assoc a]
        exact mul_le_mul_of_nonneg_right (le_max_right a₀ B) hCoeff
      _≤(h-1:ℕ) := hlog
      _≤(k:ℝ) := by exact_mod_cast (show h-1≤k by omega)
  have hν₀ := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ hν₀)
  have hsN : c*((L*W:ℕ):ℝ)≤s^2 := by
    rw [Nat.mul_comm L W]
    change c*N≤s^2
    have he : s^2=N*bulkMeanDensityLimit W z := Real.sq_sqrt (mul_nonneg hN₀.le hν₀.le)
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN₀.le
  have hRoot : 1≤Real.sqrt ((W*k:ℕ):ℝ) := Real.one_le_sqrt.mpr
    (by exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hk₀))
  have hRatio : R/s≤δ/16 := by
    calc
      _≤R*(Real.sqrt ((W*k:ℕ):ℝ)/s) := by
        rw [div_eq_mul_inv,div_eq_mul_inv (Real.sqrt _)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (inv_nonneg.mpr hs.le) hRoot) hR
      _≤R*Real.sqrt (q/c) := mul_le_mul_of_nonneg_left
        (sqrt_referenceSize_div_unfoldingScale_le hW hL₀ k hc hν) hR
      _≤_ := hSmall
  refine ⟨?_,?_,hDensity W L k hW hL hk (hUpper W k hW hk hRef) z hz hν R hR hSmall,?_⟩
  · have he : (‖(0:ℂ)‖+R)/s≤δ/8 := by simp only [norm_zero,zero_add]; linarith
    simpa only [zero_div,add_zero] using unfolded_closedBall_subset_bulk hδ hδ'.le hs hz he
  · intro w hw
    have hw' : ‖w‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hw
    have he : (‖w‖+0)/s≤δ/8 := by
      rw [add_zero]
      exact (div_le_div_of_nonneg_right hw' hs.le).trans (by linarith)
    have he' := unfolded_closedBall_subset_bulk hδ hδ'.le hs hz he
    exact he' (mem_closedBall_self (by rw [zero_div]))
  · intro u r hr hGeom
    have hRad : r/s≤1 := by
      have he := (div_le_div_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans hGeom)
        hs.le).trans hRatio
      linarith
    have hBulk : (‖u‖+r)/s≤δ/8 :=
      (div_le_div_of_nonneg_right hGeom hs.le).trans (by linarith)
    have he := hCut P ((by decide : 3≤6).trans hL) hW hk₀ hh hhL hP hhk hlog₀ hs hsN hz
      u r hr hRad hBulk (hOpen _ _ hW (by omega)) (hOpen _ _ hW hM)
    rwa [Nat.mul_comm L W] at he

end NHBandPoisson
