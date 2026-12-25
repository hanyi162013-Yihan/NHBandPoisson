module

public import NHBandPoisson.GrowingDensityPinnedConditionalBranchRate
public import NHBandPoisson.GrowingDensityPinnedRawBranchTypicalComparison

/-! The first estimate in gd-score for the actual raw branch sums.
The local flat table event supplies all padded transfer inputs. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem growingDensity_pinnedFlatRow_capacity_le {n W : ℕ} (hW : 0<W)
    (r i : Fin (n+1)) (q ε : ℝ) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (h : growingDensityPinnedFlatRow W q ε x i) :
    |(growingDensityPinnedTableCapacity W r x.1 i:ℝ)/(W:ℝ)-(1-q)|≤ε+1/(W:ℝ) := by
  let s : ℕ := if i=r then 1 else 0
  have hs : s≤1 := by unfold s; split <;> omega
  have hL := (mem_kernelAllForcedProfiles hW x.1).mp (Finset.mem_sigma.mp hx).1 i
  have hw : (0:ℝ)<W := Nat.cast_pos.mpr hW
  have hC : (growingDensityPinnedTableCapacity W r x.1 i:ℝ)=(W:ℝ)-(s:ℝ)-(x.1 i:ℝ) := by
    change ((W-s-x.1 i:ℕ):ℝ)=_
    rw [Nat.cast_sub (show x.1 i≤W-s by omega),Nat.cast_sub (show s≤W by omega)]
  have hForced : |(x.1 i:ℝ)/(W:ℝ)-q|≤ε :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (h i (Or.inl rfl))
  rw [hC,show ((W:ℝ)-(s:ℝ)-(x.1 i:ℝ))/(W:ℝ)-(1-q)=
      -((x.1 i:ℝ)/(W:ℝ)-q)-(s:ℝ)/(W:ℝ) by field_simp [hw.ne']; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (by positivity : 0≤(s:ℝ)/(W:ℝ))]
  exact add_le_add hForced (div_le_div_of_nonneg_right (by exact_mod_cast hs) hw.le)

private theorem growingDensity_pinnedFlatRow_cell_le {n W : ℕ}
    (i j : Fin (n+1)) (q ε : ℝ) (x : KernelFullTable n) (h : growingDensityPinnedFlatRow W q ε x i)
    (hAdj : OpenAdjacent i j) :
    |(x.2 i j:ℝ)/(W:ℝ)-(1-q)/3|≤ε :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (h j hAdj)

private theorem abs_growingDensity_perronPairExpectation_le {q : ℝ} (hq : 0≤q) (hq' : q<1)
    (f : Fin 2 → Fin 2 → ℝ) (B : ℝ) (hB : ∀ i j, |f i j|≤B) :
    |growingDensityPerronPairExpectation q f|≤B := by
  let w (i j : Fin 2) := kernelReferenceTransfer q i j*growingDensityTransferPerronProjection q j i
  have hw (i j : Fin 2) : 0<w i j :=
    mul_pos (kernelReferenceTransfer_pos hq hq' _ _) (growingDensityTransferPerronProjection_pos hq hq' _ _)
  have hZ : 0<∑ i,∑ j,w i j := Finset.sum_pos
    (fun i _ ↦ Finset.sum_pos (fun j _ ↦ hw i j) Finset.univ_nonempty) Finset.univ_nonempty
  change |(∑ i,∑ j,w i j*f i j)/(∑ i,∑ j,w i j)|≤_
  rw [abs_div,abs_of_pos hZ]
  apply (div_le_iff₀ hZ).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_of_pos (hw i j),mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB i j) (hw i j).le

theorem exists_growingDensityPinnedRawBranchRatio_widthRate {Q : ℝ}
    (hQ₀ : 0≤Q) (hQ₁ : Q<1) (M D N : ℝ) (hM : 0≤M) (hD : 0≤D) (hN : 0≤N) :
    ∃ a>0, ∃ C≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ l b : ℕ,
      let m := (l+k)+(k+b+1)
      let j := growingDensitySignWindowMiddle (l+k) (k+b)
      let r := j.succ.castSucc
      ((m+2:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) →
      2*growingDensityPinnedBufferLength W≤r.val →
      r.val+2*growingDensityPinnedBufferLength W≤m+1 →
      ∀ y : Fin (m+1) → ℝ, (∀ e, |y e|≤D) →
      (∀ u : Fin (k+(k+1)),
        |y (growingDensityPaddedSignWindowIndex l k b u).castSucc|≤N*(W:ℝ)^(-(1:ℝ)/20) ∧
        |y (growingDensityPaddedSignWindowIndex l k b u).succ|≤N*(W:ℝ)^(-(1:ℝ)/20)) →
      |growingDensityPinnedRawBranchSum W r false q y /
        growingDensityPinnedRawBranchSum W r true q y-1-growingDensityFrozenPinRatioLimit q|≤
          C*(W:ℝ)^(-(1:ℝ)/40) := by
  obtain ⟨L,hL,hTransfer⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ₀ hQ₁
  let A := 3+N
  have hA : 0<A := by unfold A; positivity
  obtain ⟨a,ha,K,hK,hTable⟩ := exists_growingDensityPinnedFixedTableBranchMass_widthRate
    hQ₀ hQ₁ D (L*A) A hD (mul_nonneg hL hA.le) hA.le
  let δ := 1-Q
  have hδ : 0<δ := sub_pos.mpr hQ₁
  have hδ₁ : δ≤1 := by unfold δ; linarith
  let B := δ⁻¹
  have hB : 0≤B := inv_nonneg.mpr hδ.le
  refine ⟨a,ha,2*(K+B),by positivity,?_⟩
  have hRaw := eventually_growingDensityPinnedRawBranchRatio_le_of_typical δ D M (a+2)
    hδ hδ₁ hD hM (by positivity)
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hCast).eventually_le_const
    (show 0<δ/(2*A) by positivity)
  filter_upwards [hTable,hRaw,eventually_ge_atTop (2:ℕ),hSmall,
    (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1] with W hTable hRaw hW hSmall hLog
  intro k q hq l b m j r hPath hLeft hRight y hy hY
  let w : ℝ := W
  let p := w^(-(1:ℝ)/20)
  let t := w^(-(1:ℝ)/40)
  let φ := Real.log (2*w)
  have hWpos : 0<W := by omega
  have hw : 0<w := by unfold w; exact_mod_cast hWpos
  have hw₂ : 2≤w := by unfold w; exact_mod_cast hW
  have hp : 0≤p := by unfold p; positivity
  have ht : 0≤t := by unfold t; positivity
  have hE : A*p≤δ/2 := by
    have hs : p≤δ/(2*A) := by simpa only [Function.comp_apply,p,w,neg_div] using hSmall
    have hh := (le_div_iff₀ (show 0<2*A by positivity)).mp hs
    linarith only [hh]
  have hφ : 1≤φ := hLog.trans (Real.log_le_log hw (by linarith))
  have hPad : (k:ℝ)≤a*φ+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg ha.le (zero_le_one.trans hφ))).le
  have hWindow (i : Fin (m+2)) (hi : |(i.val:ℝ)-(r.val:ℝ)|≤(k:ℝ)+1) :
      i∈growingDensityPinnedLogWindow (a+2) W r := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,hi.trans (by nlinarith only [hPad,hφ])⟩
  have hinv : 1/w≤p := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv' : 1/w≤t := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hTwo : 2*p≤A*p := mul_le_mul_of_nonneg_right (by unfold A; linarith) hp
  have hThree : 3*p≤A*p := mul_le_mul_of_nonneg_right (by unfold A; linarith) hp
  have hN' : N*p≤A*p := mul_le_mul_of_nonneg_right (by unfold A; linarith) hp
  have hMid : growingDensityPaddedSignWindowIndex l k b (growingDensitySignWindowMiddle k k)=j := by
    apply Fin.ext
    rfl
  have hRy := hY (growingDensitySignWindowMiddle k k)
  rw [hMid] at hRy
  have hLocal (x : KernelFullTable (m+1)) (hx : x∈growingDensityPinnedFeasibleTables W r)
      (hGood : ∀ i∈growingDensityPinnedLogWindow (a+2) W r,growingDensityPinnedFlatRow W q (2*p) x i) :
      |growingDensityPinnedFixedTableBranchMass W r false q y x-
        (1+growingDensityFrozenPinRatioLimit q)*growingDensityPinnedFixedTableBranchMass W r true q y x|≤
        (K*t)*growingDensityPinnedFixedTableBranchMass W r true q y x := by
    have hCap (i : Fin (m+2)) (hi : i∈growingDensityPinnedLogWindow (a+2) W r) :
        |(growingDensityPinnedTableCapacity W r x.1 i:ℝ)/w-(1-q)|≤A*p := by
      exact (growingDensity_pinnedFlatRow_capacity_le hWpos r i q (2*p) x hx (hGood i hi)).trans
        ((add_le_add_right hinv _).trans ((by ring : 2*p+p=3*p).le.trans hThree))
    have hr : r∈growingDensityPinnedLogWindow (a+2) W r := hWindow r (by rw [sub_self,abs_zero]; positivity)
    refine hTable q hq l b y hy x hx (hCap r hr) (hRy.1.trans hN') (hRy.2.trans hN') ?_
    intro u a₀ b₀
    let e := growingDensityPaddedSignWindowIndex l k b u
    let i := e.succ.castSucc
    let i' := e.succ.succ
    let owner := growingDensityPinnedColumnOwner r e.succ
    have huv : (u.val:ℝ)≤2*(k:ℝ) := by
      have hu := u.isLt
      exact_mod_cast (show u.val≤2*k by omega)
    have hu₀ : (0:ℝ)≤u.val := Nat.cast_nonneg _
    have hi : i∈growingDensityPinnedLogWindow (a+2) W r := hWindow i (by
      change |((l+u.val+1:ℕ):ℝ)-((l+k+1:ℕ):ℝ)|≤_
      push_cast
      exact abs_le.mpr ⟨by linarith only [hu₀],by linarith only [huv]⟩)
    have hi' : i'∈growingDensityPinnedLogWindow (a+2) W r := hWindow i' (by
      change |((l+u.val+1+1:ℕ):ℝ)-((l+k+1:ℕ):ℝ)|≤_
      push_cast
      exact abs_le.mpr ⟨by linarith only [hu₀],by linarith only [huv]⟩)
    have hInc := growingDensityPinnedColumnOwner_incident r e.succ
    have hAdj : OpenAdjacent i owner := by
      rcases hInc with he|he
      · exact Or.inl he.symm
      · rw [show owner=i' from he]
        exact Or.inr (Or.inl rfl)
    have hAdj' : OpenAdjacent i' owner := by
      rcases hInc with he|he
      · rw [show owner=i from he]
        exact Or.inr (Or.inr rfl)
      · exact Or.inl he.symm
    have ha₁ := hCap i hi
    have hp₁ := (growingDensity_pinnedFlatRow_cell_le i owner q (2*p) x (hGood i hi) hAdj).trans hTwo
    have hm₁ := (growingDensity_pinnedFlatRow_cell_le i' owner q (2*p) x (hGood i' hi') hAdj').trans hTwo
    have h := hTransfer q hq (A*p) (by positivity) hE _ _ _ _ _ ha₁ hp₁ hm₁
      ((hY u).1.trans hN') ((hY u).2.trans hN') a₀ b₀
    change |growingDensityPinnedTransverseInteriorTransfer W r q y x e a₀ b₀-kernelReferenceTransfer q a₀ b₀|≤_ at h
    rwa [← mul_assoc] at h
  have h := hRaw (m+1) hPath r q hq.1 (by unfold δ; linarith [hq.2]) y hy hLeft hRight
    (K*t) (mul_nonneg hK ht) hLocal
  have hC : |1+growingDensityFrozenPinRatioLimit q|≤B := by
    rw [← growingDensityPerronPairExpectation_frozenRootRatio hq.1 (hq.2.trans_lt hQ₁)]
    exact abs_growingDensity_perronPairExpectation_le hq.1 (hq.2.trans_lt hQ₁) _ B
      (abs_growingDensityFrozenPinDistinguishedRatio_le hQ₁ hq)
  refine h.trans ?_
  change (K*t+|1+growingDensityFrozenPinRatioLimit q| * w⁻¹)/(1-w⁻¹)≤2*(K+B)*t
  have hwI : 0≤w⁻¹ := inv_nonneg.mpr hw.le
  have hwHalf : w⁻¹≤1/2 := by
    rw [← one_div]
    exact (div_le_iff₀ hw).mpr (by linarith)
  have hNum : K*t+|1+growingDensityFrozenPinRatioLimit q| * w⁻¹≤(K+B)*t := by
    have hh := mul_le_mul hC (by simpa [one_div] using hinv') hwI hB
    linarith only [hh]
  exact (div_le_div₀ (by positivity) hNum (by norm_num : (0:ℝ)<1/2)
    (show 1/2≤1-w⁻¹ by linarith)).trans_eq (by ring)

end NHBandPoisson
