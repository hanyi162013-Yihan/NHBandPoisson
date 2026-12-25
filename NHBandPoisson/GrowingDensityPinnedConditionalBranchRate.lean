module

public import NHBandPoisson.GrowingDensityPinnedConditionalBranchMean
public import NHBandPoisson.GrowingDensityPinnedSignWindowSlicing

/-! For an actual table, combine the root quotient and transverse
conditional sign distribution at the logarithmically padded pin. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem exists_growingDensityPinnedFixedTableBranchMass_widthRate {Q : ℝ}
    (hQ₀ : 0≤Q) (hQ₁ : Q<1) (D C A : ℝ) (hD : 0≤D) (hC : 0≤C) (hA : 0≤A) :
    ∃ a>0, ∃ K≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ l b : ℕ,
      let m := (l+k)+(k+b+1)
      let j := growingDensitySignWindowMiddle (l+k) (k+b)
      let r := j.succ.castSucc
      ∀ y : Fin (m+1) → ℝ, (∀ e, |y e|≤D) →
      ∀ x : KernelFullTable (m+1), x∈growingDensityPinnedFeasibleTables W r →
      |((growingDensityPinnedTableCapacity W r x.1 r:ℝ)/(W:ℝ))-(1-q)|≤A*(W:ℝ)^(-(1:ℝ)/20) →
      |y j.castSucc|≤A*(W:ℝ)^(-(1:ℝ)/20) → |y j.succ|≤A*(W:ℝ)^(-(1:ℝ)/20) →
      (∀ u i h, |growingDensityPinnedTransverseInteriorTransfer W r q y x
          (growingDensityPaddedSignWindowIndex l k b u) i h-kernelReferenceTransfer q i h|≤
          C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q i h) →
      |growingDensityPinnedFixedTableBranchMass W r false q y x-
        (1+growingDensityFrozenPinRatioLimit q)*growingDensityPinnedFixedTableBranchMass W r true q y x|≤
        K*(W:ℝ)^(-(1:ℝ)/40)*growingDensityPinnedFixedTableBranchMass W r true q y x := by
  obtain ⟨a,ha,hSign⟩ := exists_growingDensity_fullSignWindow_widthRate hQ₀ hQ₁
  obtain ⟨C₀,hC₀,J,hJ,hRoot⟩ := exists_growingDensity_rootBranchTransferRatio_relative hQ₀ hQ₁
  let δ := 1-Q
  have hδ : 0<δ := sub_pos.mpr hQ₁
  let F := δ⁻¹
  let K := J*(A+1)*F+20*F
  have hF : 0≤F := inv_nonneg.mpr hδ.le
  have hK : 0≤K := by unfold K; positivity
  refine ⟨a,ha,K,hK,?_⟩
  let θ := min (δ/(2*(A+1))) (1/(2*(C₀+1)*(A+1)))
  have hθ : 0<θ := lt_min (by positivity) (by positivity)
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hCast).eventually_le_const hθ
  filter_upwards [hSign C hC,eventually_ge_atTop (2:ℕ),hSmall,hCast.eventually_ge_atTop (12/δ)]
    with W hSign hW hSmall hLarge
  intro k q hq l b m j r y hy x hx hCap hLlog hRlog hEntry
  let w : ℝ := W
  let p := w^(-(1:ℝ)/20)
  let e := (A+1)*p
  let u : ℝ := (growingDensityPinnedTableCapacity W r x.1 r:ℝ)/w
  let v : ℝ := ((W-1:ℕ):ℝ)/w
  have hWpos : 0<W := by omega
  have hw : 0<w := by unfold w; exact_mod_cast hWpos
  have hw₁ : 1≤w := by unfold w; exact_mod_cast (show 1≤W by omega)
  have hδW : 12≤δ*(W:ℝ) := by simpa only [mul_comm δ (W:ℝ)] using (div_le_iff₀ hδ).mp hLarge
  have hq' : q≤1-δ := by unfold δ; linarith [hq.2]
  have hp : 0≤p := by unfold p; positivity
  have he : 0≤e := by unfold e; positivity
  have hs : p≤θ := by simpa only [Function.comp_apply,p,w,neg_div] using hSmall
  have hE : e≤δ/2 := by
    have hh := (le_div_iff₀ (show 0<2*(A+1) by positivity)).mp (hs.trans (min_le_left _ _))
    unfold e
    nlinarith only [hh]
  have hE' : C₀*e≤1/2 := by
    have hh := (le_div_iff₀ (show 0<2*(C₀+1)*(A+1) by positivity)).mp (hs.trans (min_le_right _ _))
    unfold e
    nlinarith only [hh,mul_nonneg (show 0≤A+1 by positivity) hp]
  have hEp : A*p≤e := by unfold e; nlinarith only [hp]
  have hEp' : p≤e := by unfold e; nlinarith only [mul_nonneg hA hp]
  have hu : |u-(1-q)|≤e := hCap.trans hEp
  have hu₀ : 0<u := by
    unfold δ at hE hδ
    linarith only [(abs_le.mp hu).1,hE,hδ,hq.2]
  have hApos : 0<growingDensityPinnedTableCapacity W r x.1 r := by
    by_contra! h
    have h' : growingDensityPinnedTableCapacity W r x.1 r=0 := Nat.eq_zero_of_le_zero h
    simp [u,h'] at hu₀
  have hv : |v-1|≤e := by
    have hEq : v-1=-(1/w) := by
      unfold v w
      rw [Nat.cast_sub (show 1≤W by omega),Nat.cast_one]
      field_simp [show (W:ℝ)≠0 from hw.ne']
      ring
    rw [hEq,abs_neg,abs_of_nonneg (by positivity : 0≤1/w)]
    have hPow := Real.rpow_le_rpow_of_exponent_le hw₁ (show (-1:ℝ)≤-(1:ℝ)/20 by norm_num)
    rw [Real.rpow_neg_one,← one_div w] at hPow
    exact hPow.trans hEp'
  let g := growingDensitySignWindowPair (l+k) (k+b) (growingDensityFrozenPinDistinguishedRatio q)
  have hClose (s : Fin (m+1) → Fin 2) :
      |growingDensityPinnedFixedSignBranchRatio W r (kernelPathSignEquiv (m+1) s) q y x-g s|≤J*e*F := by
    rw [growingDensityPinnedFixedSignBranchRatio_eq_rootTransferRatio hW q hq.1
      (hq.2.trans_lt hQ₁) y x j s hApos D hD hy]
    change |growingDensityRootBranchTransferRatio q u v (y j.castSucc) (y j.succ) (s j.castSucc) (s j.succ)-
      growingDensityFrozenPinDistinguishedRatio q (s j.castSucc) (s j.succ)|≤_
    exact (hRoot q hq e he hE hE' u v _ _ hu hv (hLlog.trans hEp) (hRlog.trans hEp) _ _).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_growingDensityFrozenPinDistinguishedRatio_le hQ₁ hq _ _))
        (mul_nonneg hJ he))
  let T := growingDensityPinnedTransverseInteriorTransfer W r q y x
  let L := growingDensityPinnedTransverseStart W r q y x
  let R := growingDensityPinnedTransverseEnd W r q y x
  obtain ⟨hL,hR,hT⟩ := growingDensityPinnedTransverseSignFactors_nonneg r q D hq.1
    (hq.2.trans hQ₁.le) hD y hy x
  obtain ⟨A₀,A₁,C₁,C₀,hSplit,hSlice,hPre,hPost⟩ := growingDensity_exists_signWindow_split (l:=l) (k:=k) (r:=b) T
  have hMean : let z := growingDensityPinnedTransverseSignWeight W r q y x
      (0<∑ s,z s) → |(∑ s,z s*g s)/(∑ s,z s)-(1+growingDensityFrozenPinRatioLimit q)|≤20*F*w^(-(1:ℝ)/40) := by
    intro z hz
    change 0<∑ s,growingDensityTransferSignWeight L R T s at hz
    change |growingDensitySignWindowExpectation L R T (growingDensityFrozenPinDistinguishedRatio q)-
      (1+growingDensityFrozenPinRatioLimit q)|≤_
    rw [← growingDensityPerronPairExpectation_frozenRootRatio hq.1 (hq.2.trans_lt hQ₁),← hSplit]
    rw [← hSplit] at hz
    refine hSign q hq l b A₀ C₀ (fun i h j ↦ hPre i h j (fun u ↦ hT u h j))
      (fun i h j ↦ hPost i h j (fun u ↦ hT u h j)) L R hL hR A₁ (T j) C₁ ?_ hz
      (growingDensityFrozenPinDistinguishedRatio q) F (abs_growingDensityFrozenPinDistinguishedRatio_le hQ₁ hq)
    intro i h j
    rw [hSlice]
    exact hEntry i h j
  have h := abs_growingDensityPinnedFixedTableBranchMass_sub_le_of_signMeans hW r q δ D
    hq.1 hδ hq' hδW hD y hy x hx hApos g (1+growingDensityFrozenPinRatioLimit q) _ _ hClose hMean
  have ht : 0≤growingDensityPinnedFixedTableBranchMass W r true q y x := by
    unfold growingDensityPinnedFixedTableBranchMass
    apply Finset.sum_nonneg
    intro κ _
    let Z := growingDensityPinnedFixedSignTableNormalizer W r true κ q y
    have hZ : 0<Z := (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
      0<growingDensityPinnedFixedSignNormalizerLower W (m+1) δ D).trans_le
      (growingDensityPinnedFixedSignTableNormalizer_lower hW r true κ q δ D hq.1 hδ hq' hδW hD y hy)
    have hh := (growingDensityPinnedFixedSignTableProbability_bounds hW r true κ q δ D
      hq.1 hδ hq' hδW hD y hy x hx).1
    change 0≤growingDensityPinnedFixedSignTableWeight W r true κ q y x/Z at hh
    simpa only [zero_mul] using (le_div_iff₀ hZ).mp hh
  apply h.trans (mul_le_mul_of_nonneg_right _ ht)
  have hPow : p≤w^(-(1:ℝ)/40) := Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
  change J*e*F+20*F*w^(-(1:ℝ)/40)≤ K*w^(-(1:ℝ)/40)
  unfold K e
  nlinarith only [mul_le_mul_of_nonneg_left hPow (show 0≤J*(A+1)*F by positivity)]

end NHBandPoisson
