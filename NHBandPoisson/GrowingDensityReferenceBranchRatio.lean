module

public import NHBandPoisson.GrowingDensityReferenceLocalWindow
public import NHBandPoisson.GrowingDensityPinnedAnalyticScore
public import NHBandPoisson.GrowingDensityPinnedRawBranchWidthRate

/-! The raw table comparison gives the branch ratio of the actual
reference-path marginal throughout the concentrated good event. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

set_option maxHeartbeats 1100000 in
theorem eventually_growingDensityReferencePinned_branchRatio {δ κ K : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hκ : 0<κ) (hK : 0≤K) :
    ∃ L≥0, ∀ᶠ k : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
      let W := k+2
      let r := (growingDensityReferencePin κ (0:Fin W)).1
      ∀ y∈growingDensityPinnedGoodEvent (δ/2) (growingDensityDiskGoodRadius K W),
        |growingDensityPinnedBranchRatio k r q y-growingDensityFrozenPinRatioLimit q|≤
          L*growingDensityDiskMomentRate W := by
  let Q := 1-δ/2
  let M := 4*κ+3
  let D := Real.log 20
  let U := K+D
  have hQ₀ : 0≤Q := by unfold Q; linarith
  have hQ₁ : Q<1 := by unfold Q; linarith
  have hM : 0≤M := by unfold M; positivity
  have hD : 0<D := Real.log_pos (by norm_num)
  have hU : 0≤U := by unfold U; positivity
  have hδ₂ : 0<δ/2 := by positivity
  obtain ⟨a,ha,L,hL,hRaw⟩ :=
    exists_growingDensityPinnedRawBranchRatio_widthRate hQ₀ hQ₁ M D U hM hD.le hU
  let δ' := 6/(a+1)
  have hδ' : 0<δ' := by unfold δ'; positivity
  refine ⟨L,hL,?_⟩
  have hScale : Tendsto (fun k : ℕ ↦ k+2) atTop atTop := tendsto_add_atTop_nat 2
  filter_upwards [hScale.eventually hRaw,
    hScale.eventually (eventually_growingDensityReferencePath_tableGeometry hκ),
    hScale.eventually (eventually_growingDensityReferenceGoodEvent_logWindow hδ₂ hκ hK ha.le),
    hScale.eventually (eventually_growingDensityDiskGoodRadius_le_transferRate hU),
    hScale.eventually (eventually_growingDensityDiskGoodRadius_lt hK hD),
    hScale.eventually (eventually_growingDensityReferenceMomentPadding_fits hδ' hκ)] with
    k hRaw hGeo hBox hRate hCutoff hPad
  intro q hq W r y hy
  let R := ⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊
  let p := growingDensitySignWindowPadding a W
  let x := Real.log (2*(W:ℝ))
  have hx : 0≤x := by
    apply Real.log_nonneg
    unfold W
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hp : p≤growingDensityMomentPadding δ' W := by
    apply Nat.ceil_mono
    have hEq : 6*x/δ'=(a+1)*x := by unfold δ'; field_simp <;> ring
    change a*x≤6*x/δ'
    rw [hEq]
    linarith
  have hpR : p+1≤R := by
    change 2*growingDensityMomentPadding δ' W+3≤R at hPad
    omega
  let l := R-p-1
  let m := (l+p)+(p+l+1)
  let j := growingDensitySignWindowMiddle (l+p) (p+l)
  let s := j.succ.castSucc
  have hl : l+p+1=R := by unfold l; omega
  have hm : m+1=2*R := by unfold m; omega
  have hs : s.val=R := by
    simpa only [s,j,growingDensitySignWindowMiddle,Fin.val_castSucc,Fin.val_succ,Fin.val_natAdd,
      Fin.val_zero,add_zero] using hl
  have hGeo₁ : ((m+2:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) := by
    have hEq : m+2=2*R+1 := by omega
    rw [hEq]
    exact hGeo.1
  have hGeo₂ : 2*growingDensityPinnedBufferLength W≤s.val := by rw [hs]; exact hGeo.2
  have hGeo₃ : s.val+2*growingDensityPinnedBufferLength W≤m+1 := by omega
  have hOffsets (u : Fin (p+(p+1))) :
      let i := growingDensityPaddedSignWindowIndex l p l u
      (growingDensityPathOffset R i.castSucc).natAbs≤p+1 ∧
      (growingDensityPathOffset R i.succ).natAbs≤p+1 := by
    intro i
    have hi : i.val=l+u.val := rfl
    have hu : u.val<p+(p+1) := u.isLt
    constructor
    · simp only [growingDensityPathOffset,Fin.val_castSucc,hi]
      omega
    · simp only [growingDensityPathOffset,Fin.val_succ,hi]
      omega
  have hApply : ∀ z : Fin (m+1)→ℝ, (∀ i, |z i|≤D) →
      (∀ i, (growingDensityPathOffset R i).natAbs≤p+1 →
        |z i|≤U*(W:ℝ)^(-(1:ℝ)/20)) →
      |growingDensityPinnedBranchRatio k s q z-growingDensityFrozenPinRatioLimit q|≤
        L*growingDensityDiskMomentRate W := by
    intro z hD' hZ
    rw [growingDensityPinnedBranchRatio_eq_raw]
    have hEstimate := hRaw q hq l l hGeo₁ hGeo₂ hGeo₃ z hD' ?_
    · simpa only [growingDensityDiskMomentRate,neg_div] using hEstimate
    · intro u
      let i := growingDensityPaddedSignWindowIndex l p l u
      exact ⟨hZ i.castSucc (hOffsets u).1,hZ i.succ (hOffsets u).2⟩
  have hTransport : ∀ {n : ℕ}, n=m+1 → ∀ r' : Fin (n+1), r'.val=R →
      ∀ z : Fin n→ℝ, (∀ i, |z i|≤D) →
      (∀ i, (growingDensityPathOffset R i).natAbs≤p+1 →
        |z i|≤U*(W:ℝ)^(-(1:ℝ)/20)) →
      |growingDensityPinnedBranchRatio k r' q z-growingDensityFrozenPinRatioLimit q|≤
        L*growingDensityDiskMomentRate W := by
    intro n hn r' hr' z hz₁ hz₂
    subst n
    have he : r'=s := Fin.ext (hr'.trans hs.symm)
    subst r'
    exact hApply z hz₁ hz₂
  exact hTransport hm.symm r rfl y
    (abs_le_log20_of_mem_growingDensityPinnedGoodEvent hδ₂ hCutoff.le hy)
    (fun i hi ↦ (hBox y hy i hi).trans hRate)

end NHBandPoisson
