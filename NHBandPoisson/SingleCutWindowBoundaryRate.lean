module

public import NHBandPoisson.UnfoldedCutPairWindowMassBound
public import Mathlib.Topology.MetricSpace.Thickening

/-! A quantitative comparison for general bounded Borel windows.
Its error depends on the area of a thin neighborhood of the frontier. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

theorem mem_window_iff_in_ball_outside_frontier_thickening {S : Set ℂ} {w : ℂ} {r : ℝ}
    (hr : 0<r) (hw : w∉thickening r (frontier S)) :
    ∀ v∈ball w r,v∈S ↔ w∈S := by
  have hFront (v : ℂ) (hv : v∈ball w r) : v∉frontier S := by
    intro he
    exact hw (mem_thickening_iff.mpr ⟨v,he,by simpa only [dist_comm w v] using mem_ball.mp hv⟩)
  have hSub : ball w r⊆interior S ∪ interior Sᶜ := by
    intro v hv
    by_cases h : v∈closure S
    · apply Or.inl
      by_contra hn
      exact hFront v hv ⟨h,hn⟩
    · apply Or.inr
      rw [interior_compl]
      exact h
  have hDis : Disjoint (interior S) (interior Sᶜ) :=
    Set.disjoint_left.mpr fun v hv he ↦ interior_subset he (interior_subset hv)
  obtain hI|hO := (convex_ball w r).isPreconnected.subset_or_subset isOpen_interior isOpen_interior hDis hSub
  · exact fun v hv ↦ iff_of_true (interior_subset (hI hv)) (interior_subset (hI (mem_ball_self hr)))
  · exact fun v hv ↦ iff_of_false (interior_subset (hO hv)) (interior_subset (hO (mem_ball_self hr)))

theorem frontier_thickening_subset_closedBall_add_one {S : Set ℂ} {R r : ℝ}
    (hSub : S⊆closedBall (0:ℂ) R) (hr : r≤1) :
    thickening r (frontier S)⊆closedBall (0:ℂ) (R+1) := by
  intro w hw
  obtain ⟨v,hv,hDist⟩ := mem_thickening_iff.mp hw
  have hV : dist v 0≤R := closure_minimal hSub isClosed_closedBall (frontier_subset_closure hv)
  apply mem_closedBall.mpr
  have h := dist_triangle w v 0
  linarith

set_option maxHeartbeats 1550000 in
theorem exists_cutPair_unfoldedWindowGap_le_boundaryLayer {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    {ν : ℕ→ℂ→ℝ} (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    ∃ C≥0,∃ D>0,∀ W L : ℕ→ℕ,
      (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
      SingleCutBandwidthScale W L → ∀ R>0,
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ S T : Set ℂ,MeasurableSet S → MeasurableSet T →
        S⊆closedBall (0:ℂ) R → T⊆closedBall (0:ℂ) (R+1) →
        let N := W n*L n
        let r := (N:ℝ)⁻¹
        (∀ w∉T,∀ v∈ball w r,v∈S ↔ w∈S) →
        let s := Real.sqrt ((N:ℝ)*ν (W n) z)
        (∫ A : BandMatrix (W n) (L n),|(scaledBandWindowCount s z S A:ℝ)-
          (scaledBandWindowCount s z S (cutPeriodicWrap A):ℝ)| ∂matrixLaw (W n) (L n))≤
          C*volume.real T+D*volume.real S*singleCutBandwidthRatio (W n) N := by
  obtain ⟨A,hA,b,hb,hGap⟩ := exists_cutPair_unfoldedDiskGap_rate hδ hδ' (p:=3) (by norm_num) hc hν
  obtain ⟨C,hC,hMass⟩ := exists_cutPair_unfoldedWindow_pairMean_upper hδ hδ' hc hν
  let D := (A+b)/Real.pi
  have hD : 0<D := by unfold D; positivity
  refine ⟨C,hC,D,hD,?_⟩
  intro W L hW hL hN hScale R hR
  let N (n : ℕ) := W n*L n
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hGap W L hW hL hN hScale (R+1) (by positivity),
    hMass W L hW hL hN hScale (R+1) (by positivity), hLog.eventually_ge_atTop 1] with n hG hM hLog₁
  intro z hz S T hS hT hSR hTR N' r hLayer s
  let μ := matrixLaw (W n) (L n)
  let X (A' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A' j-z)
  let Y (A' : BandMatrix (W n) (L n)) := X (cutPeriodicWrap A')
  let β := singleCutBandwidthRatio (W n) (N n)
  let Δ := A*r^2*β+b*(N n:ℝ)^(-(3:ℝ))
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N n:ℝ) := by
    change (0:ℝ)<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hN₁ : 1≤(N n:ℝ) := by
    change (1:ℝ)≤((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW₀ hL₀)
  have hr : 0<r := inv_pos.mpr hN₀
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hN₁
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := hX.comp (measurePreserving_cutPeriodicWrap _ _).measurable
  have hFin : (volume : Measure ℂ) S≠∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSR)
  have hDiff (w : ℂ) (hw : w∈S) :
      (∫ A',|configurationDiskCount (X A') w r-configurationDiskCount (Y A') w r| ∂μ)≤Δ := by
    have hWn : ‖w‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hSR hw
    exact hG z hz w r hr.le (add_le_add hWn hr₁)
  have hComp := integral_abs_setCount_sub_le_of_diskComparison μ hX hY hS hT hFin hr hLayer hDiff
  have hTBound : (∫ A' : BandMatrix (W n) (L n),(scaledBandWindowCount s z T A':ℝ)+
      (scaledBandWindowCount s z T (cutPeriodicWrap A'):ℝ) ∂μ)≤C*volume.real T :=
    hM z hz T hT hTR
  have hInv : r≤β := inv_size_le_singleCutBandwidthRatio (hW n) hLog₁
  have hΔ' : (Real.pi*r^2)⁻¹*Δ=(A/Real.pi)*β+(b/Real.pi)*r := by
    unfold Δ
    rw [show r=(N n:ℝ)⁻¹ from rfl,Real.rpow_neg hN₀.le,Real.rpow_ofNat]
    field_simp [Real.pi_ne_zero,hN₀.ne']
  have hTerm : (Real.pi*r^2)⁻¹*(volume.real S*Δ)≤D*volume.real S*β := by
    rw [show (Real.pi*r^2)⁻¹*(volume.real S*Δ)=volume.real S*((Real.pi*r^2)⁻¹*Δ) by ring,hΔ']
    exact (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))) measureReal_nonneg).trans_eq
        (by unfold D; ring)
  have he (U : Set ℂ) (A' : BandMatrix (W n) (L n)) :
      (∑ j,U.indicator (fun _ : ℂ ↦ (1:ℝ)) (X A' j))=(scaledBandWindowCount s z U A':ℝ) :=
    (scaledBandWindowCount_cast_eq_sum s z U A').symm
  have he' (U : Set ℂ) (A' : BandMatrix (W n) (L n)) :
      (∑ j,U.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y A' j))=(scaledBandWindowCount s z U (cutPeriodicWrap A'):ℝ) :=
    he U (cutPeriodicWrap A')
  simp only [he,he'] at hComp
  exact hComp.trans (add_le_add hTBound hTerm)

theorem exists_cutPair_unfoldedWindowGap_le_frontier_thickening {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    {ν : ℕ→ℂ→ℝ} (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    ∃ C≥0,∃ D>0,∀ W L : ℕ→ℕ,
      (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
      SingleCutBandwidthScale W L → ∀ R>0,
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ S : Set ℂ,MeasurableSet S → S⊆closedBall (0:ℂ) R →
        let N := W n*L n
        let r := (N:ℝ)⁻¹
        let s := Real.sqrt ((N:ℝ)*ν (W n) z)
        (∫ A : BandMatrix (W n) (L n),|(scaledBandWindowCount s z S A:ℝ)-
          (scaledBandWindowCount s z S (cutPeriodicWrap A):ℝ)| ∂matrixLaw (W n) (L n))≤
          C*volume.real (thickening r (frontier S))+D*volume.real S*singleCutBandwidthRatio (W n) N := by
  obtain ⟨C,hC,D,hD,h⟩ := exists_cutPair_unfoldedWindowGap_le_boundaryLayer hδ hδ' hc hν
  refine ⟨C,hC,D,hD,?_⟩
  intro W L hW hL hN hScale R hR
  filter_upwards [h W L hW hL hN hScale R hR,hN.eventually_ge_atTop 1] with n hn hN₁ z hz S hS hSR
  intro N r s
  have hNr : (1:ℝ)≤N := by
    change (1:ℝ)≤((W n*L n:ℕ):ℝ)
    exact_mod_cast hN₁
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans_le hNr)
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hNr
  exact hn z hz S (thickening r (frontier S)) hS isOpen_thickening.measurableSet hSR
    (frontier_thickening_subset_closedBall_add_one hSR hr₁)
    (fun _ hw ↦ mem_window_iff_in_ball_outside_frontier_thickening hr hw)

end NHBandPoisson
