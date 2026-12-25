module

public import NHBandPoisson.GrowingDensityPinnedBranchScoreTypical
public import NHBandPoisson.GrowingDensityPinnedLogWindowFlatness

/-! The transverse log score vanishes at rate W^(-1/40) at the
tested bonds. The actual near-pin table concentration supplies the
inputs to both padded orientation windows. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem eventually_growingDensityLogWindow_anyBad_le {δ D M C s : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hD : 0≤D) (hM : 0≤M) (hC : 0≤C) :
    ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, ((n+1:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) →
      ∀ (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
      0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
      2*growingDensityPinnedBufferLength W≤r.val →
      r.val+2*growingDensityPinnedBufferLength W≤n →
      (∑ z∈growingDensityPinnedFeasibleTables W r,
        if ∃ i∈growingDensityPinnedLogWindow C W r,
          kernelReferenceRowBad W q ((W:ℝ)^(-(1:ℝ)/20)) (kernelReferenceRowsOfTable z i)
        then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤ (W:ℝ)^s := by
  have h := eventually_growingDensityPinnedFixedSignTable_anyBadRow_le_all_powers δ D M s hδ hδ₁ hD hM
  filter_upwards [h,eventually_growingDensityPinnedLogWindow_size C hC] with W h hLog
  intro n hPath r b κ q hq hq' y hy hLeft hRight
  apply h n hPath r b κ q hq hq' y hy hLeft hRight
  intro i hi
  have ht : |(i.val:ℝ)-(r.val:ℝ)|≤C*Real.log (2*(W:ℝ)) := (Finset.mem_filter.mp hi).2
  have hh := abs_le.mp (ht.trans hLog)
  have h' : r.val ≤ i.val+growingDensityPinnedBufferLength W := by
    exact_mod_cast (show (r.val:ℝ)≤(i.val:ℝ)+(growingDensityPinnedBufferLength W:ℝ) by linarith only [hh.1])
  have h'' : i.val≤r.val+growingDensityPinnedBufferLength W := by
    exact_mod_cast (show (i.val:ℝ)≤(r.val:ℝ)+(growingDensityPinnedBufferLength W:ℝ) by linarith only [hh.2])
  exact ⟨by omega,h''⟩

theorem exists_growingDensityPinnedTransverseBranchLogScore_widthRate {Q : ℝ}
    (hQ₀ : 0≤Q) (hQ₁ : Q<1) (M D N C₀ : ℝ)
    (hM : 0≤M) (hD : 0≤D) (hN : 0≤N) (hC₀ : 0≤C₀) :
    ∃ a>0, ∃ C≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ m : ℕ, ((m+2:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) →
      ∀ (r : Fin (m+2)) (i j : Fin m), i.succ=j.castSucc →
      |(i.succ.val:ℝ)-(r.val:ℝ)|≤C₀*Real.log (2*(W:ℝ)) →
      2*growingDensityPinnedBufferLength W≤r.val →
      r.val+2*growingDensityPinnedBufferLength W≤m+1 →
      (∀ b : Fin m, b=i ∨ b=j → k≤b.val ∧ b.val+k<m) →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) →
      (∀ u : Fin m, |(u.val:ℝ)-(i.val:ℝ)|≤(k:ℝ)+1 →
        |y u.castSucc|≤N*(W:ℝ)^(-(1:ℝ)/20) ∧ |y u.succ|≤N*(W:ℝ)^(-(1:ℝ)/20)) →
      |growingDensityPinnedBranchLogScore W r true q y i.succ|≤C*(W:ℝ)^(-(1:ℝ)/40) := by
  classical
  obtain ⟨L,hL,hTrans⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ₀ hQ₁
  let A := 2+N
  have hA : 0<A := by unfold A; positivity
  obtain ⟨a,ha,K,hK,hTable⟩ := exists_growingDensityPinnedFixedTableScore_widthRate
    hQ₀ hQ₁ D (L*A) A hD (mul_nonneg hL hA.le) hA.le
  let δ := 1-Q
  have hδ : 0<δ := sub_pos.mpr hQ₁
  have hδ₁ : δ≤1 := by unfold δ; linarith
  let C := C₀+a+3
  have hC : 0≤C := by unfold C; positivity
  refine ⟨a,ha,K+14,by positivity,?_⟩
  have hBad := eventually_growingDensityLogWindow_anyBad_le (s:=(-1:ℝ)) hδ hδ₁ hD hM hC
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hCast).eventually_le_const
    (show 0<δ/(2*A) by positivity)
  filter_upwards [hTable,hBad,eventually_ge_atTop (2:ℕ),hSmall,
    hCast.eventually_ge_atTop (12/δ),(Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1]
    with W hTable hBad hW hSmall hWide hLog
  intro k q hq m hPath r i j hij hNear hLeft hRight hPadded y hy hY
  let w : ℝ := W
  let p := w^(-(1:ℝ)/20)
  let t := w^(-(1:ℝ)/40)
  let φ := Real.log (2*w)
  let T := growingDensityPinnedLogWindow C W r
  let S := growingDensityPinnedFeasibleTables W r
  let bad (z : KernelFullTable (m+1)) := ∃ b∈T,kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z b)
  let G := S.filter (fun z ↦ ¬bad z)
  have hG : G⊆S := Finset.filter_subset _ _
  have hwpos : 0<W := by omega
  have hw : 0<w := Nat.cast_pos.mpr hwpos
  have hw₁ : 1≤w := by unfold w; exact_mod_cast (show 1≤W by omega)
  have hδW : 12≤δ*(W:ℝ) := by simpa only [mul_comm δ (W:ℝ)] using (div_le_iff₀ hδ).mp hWide
  have hq' : q≤1-δ := by unfold δ; linarith [hq.2]
  have hp : 0≤p := by unfold p; positivity
  have ht : 0≤t := by unfold t; positivity
  have hSmall' : A*p≤δ/2 := by
    have hs : p≤δ/(2*A) := by simpa only [Function.comp_apply,p,w,neg_div] using hSmall
    have hh := (le_div_iff₀ (show 0<2*A by positivity)).mp hs
    linarith only [hh]
  have hφ : 1≤φ := hLog.trans (Real.log_le_log hw (by linarith))
  have hKpad : (k:ℝ)≤a*φ+1 := (Nat.ceil_lt_add_one (mul_nonneg ha.le (zero_le_one.trans hφ))).le
  have hpW : 1≤w*p := by
    have h : 1/w≤p := by
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
    simpa only [mul_comm w p] using (div_le_iff₀ hw).mp h
  have hAp : p≤A*p := le_mul_of_one_le_left hp (by unfold A; linarith)
  have hAp₂ : 2*p≤A*p := mul_le_mul_of_nonneg_right (by unfold A; linarith) hp
  have hNp : N*p≤A*p := mul_le_mul_of_nonneg_right (by unfold A; linarith) hp
  have hijVal : j.val=i.val+1 := (congrArg Fin.val hij).symm
  have hLogBounds (u : Fin m) (h : |(u.val:ℝ)-(i.val:ℝ)|≤(k:ℝ)+1) :
      |y u.castSucc|≤A*p ∧ |y u.succ|≤A*p :=
    ⟨(hY u h).1.trans hNp,(hY u h).2.trans hNp⟩
  have hPadBounds (b : Fin m) (hb : b=i ∨ b=j) (u : Fin m) (h₁ : u.val≤b.val+k) (h₂ : b.val≤u.val+k) :
      |(u.val:ℝ)-(i.val:ℝ)|≤(k:ℝ)+1 := by
    have h₁' : (u.val:ℝ)≤(b.val:ℝ)+(k:ℝ) := by exact_mod_cast h₁
    have h₂' : (b.val:ℝ)≤(u.val:ℝ)+(k:ℝ) := by exact_mod_cast h₂
    have hij' : (j.val:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast hijVal
    rcases hb with h|h <;> subst b <;> exact abs_le.mpr ⟨by linarith only [h₁',h₂',hij'],by linarith only [h₁',h₂',hij']⟩
  have hRows (u : Fin m) (h : |(u.val:ℝ)-(i.val:ℝ)|≤(k:ℝ)+1) :
      u.succ.castSucc∈T ∧ u.succ.succ∈T := by
    have hK : (k:ℝ)+2+C₀*φ≤C*φ := by unfold C; nlinarith only [hKpad,hφ]
    have hLeft' : |(u.succ.castSucc.val:ℝ)-(i.succ.val:ℝ)|≤(k:ℝ)+2 := by
      change |((u.val+1:ℕ):ℝ)-((i.val+1:ℕ):ℝ)|≤_
      push_cast
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
    have hRight' : |(u.succ.succ.val:ℝ)-(i.succ.val:ℝ)|≤(k:ℝ)+2 := by
      change |((u.val+1+1:ℕ):ℝ)-((i.val+1:ℕ):ℝ)|≤_
      push_cast
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(abs_sub_le _ _ _).trans ((add_le_add hLeft' hNear).trans hK)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(abs_sub_le _ _ _).trans ((add_le_add hRight' hNear).trans hK)⟩⟩
  have hLocal (z : KernelFullTable (m+1)) (hz : z∈G) :
      |growingDensityPinnedFixedTableScoreNumerator W r true q y z i.succ|≤
        K*t*growingDensityPinnedFixedTableBranchMass W r true q y z := by
    obtain ⟨hzS,hzG⟩ := Finset.mem_filter.mp hz
    have hGood (b : Fin (m+2)) (hb : b∈T) : ¬kernelReferenceRowBad W q p (kernelReferenceRowsOfTable z b) :=
      fun h ↦ hzG ⟨b,hb,h⟩
    have hCap (b : Fin (m+2)) (hb : b∈T) : |(growingDensityPinnedTableCapacity W r z.1 b:ℝ)/w-(1-q)|≤A*p :=
      (growingDensityPinnedGoodRow_capacity_close hwpos r b z hzS (hGood b hb) hpW).trans hAp₂
    refine hTable q hq m r i j hij hPadded y hy z ?_ ?_
    · intro b hb
      have hDist := hPadBounds b hb b (by omega) (by omega)
      exact ⟨hCap b.succ.castSucc (hRows b hDist).1,(hLogBounds b hDist).1,(hLogBounds b hDist).2⟩
    · intro b hb u hu₁ hu₂ l r₀
      have hDist := hPadBounds b hb u hu₁ hu₂
      obtain ⟨hI,hI'⟩ := hRows u hDist
      let o := growingDensityPinnedColumnOwner r u.succ
      have hInc := growingDensityPinnedColumnOwner_incident r u.succ
      have hAdj : OpenAdjacent u.succ.castSucc o := by
        rcases hInc with he|he
        · exact Or.inl he.symm
        · rw [show o=u.succ.succ from he]
          exact Or.inr (Or.inl rfl)
      have hAdj' : OpenAdjacent u.succ.succ o := by
        rcases hInc with he|he
        · rw [show o=u.succ.castSucc from he]
          exact Or.inr (Or.inr rfl)
        · exact Or.inl he.symm
      have hPlus := (growingDensityPinnedGoodRow_mark_close hwpos z _ o hAdj (hGood _ hI)).trans hAp
      have hMinus := (growingDensityPinnedGoodRow_mark_close hwpos z _ o hAdj' (hGood _ hI')).trans hAp
      have h := hTrans q hq (A*p) (by positivity) hSmall' _ _ _ _ _
        (hCap _ hI) hPlus hMinus (hLogBounds u hDist).1 (hLogBounds u hDist).2 l r₀
      change |growingDensityPinnedTransverseInteriorTransfer W r q y z u l r₀-kernelReferenceTransfer q l r₀|≤_ at h
      rwa [← mul_assoc] at h
  have hTail (κ : OpenPathEdgeAssignment (m+1)) :
      (∑ z∈S\G,growingDensityPinnedFixedSignTableProbability W r true κ q y z)≤w⁻¹ := by
    have hFilter : S\G=S.filter bad := by
      ext z
      by_cases hz : z∈S <;> by_cases hb : bad z <;> simp [G,hz,hb]
    rw [hFilter,Finset.sum_filter]
    have h := hBad (m+1) hPath r true κ q hq.1 hq' y hy hLeft hRight
    rw [Real.rpow_neg_one] at h
    exact h
  have h := abs_growingDensityPinnedBranchLogScore_le_of_typical hW r true q δ D hq.1 hδ hq'
    hδW hD y hy i.succ G hG (K*t) w⁻¹ (mul_nonneg hK ht) hTail hLocal
  have hwT : w⁻¹≤t := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
  exact h.trans (by nlinarith only [hwT] : K*t+14*w⁻¹≤(K+14)*t)

end NHBandPoisson
