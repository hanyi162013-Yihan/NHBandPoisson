module

public import NHBandPoisson.GibbsSharpRangeScale

/-! Sharp log-mass tails for any true density with the polynomial
comparison to a positive reference having bounded log slopes. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem exists_gibbsComparison_sharpRangeTail {δ L η E P : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hL : 0≤L) (hη : 0<η) (hE : 0<E) (hP : 0≤P) :
    ∃ (C : ℝ) (W₀ : ℕ), 0<C ∧ ∀ (W k : ℕ), W₀≤W → 4≤k+1 → k+1≤W →
      ∀ q : ℝ, 0≤q → q≤1-δ →
      ∀ {H : RingIncrements (k+1) → ℝ} {F : RingIncrements (k+1) → ℝ≥0∞},
        Measurable H → Measurable F →
        (∀ y z,H y-H z≤L*∑ i,|y.val i-z.val i|) →
        (∀ y,F y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*gibbsWeight q W H y) →
        (∀ y∈incrementCube (k+1) η,
          gibbsWeight q W H y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*F y) →
        (∫⁻ y in {y : RingIncrements (k+1) | ∃ a b,
            logMassScale C W (k+1)<ringLogMassDiff y a b},F y ∂pinnedIncrementMeasure k)≤
          ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^(-E))*∫⁻ y,F y ∂pinnedIncrementMeasure k := by
  obtain ⟨B,hB,hErr⟩ := exists_sum_abs_periodicScore_quadratic_error
  obtain ⟨η₀,hη₀,hCurv⟩ := exists_periodicEnergyCurvature_lower hδ hδ'
  let D := E+2*P+4
  have hD : 0<D := by unfold D; positivity
  let η₁ := min η₀ (min η 1)
  have hη₁ : 0<η₁ := lt_min hη₀ (lt_min hη zero_lt_one)
  have hηC : η₁≤η₀ := min_le_left _ _
  have hηP : η₁≤η := (min_le_right _ _).trans (min_le_left _ _)
  have hηU : η₁≤1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W₀,hW₀,hL₀,hSmall⟩ := eventually_gibbsIncrementRadius_small hδ hL hD.le hη₁
  let C := gibbsSharpRangeConstant δ B L D
  refine ⟨C,W₀,gibbsSharpRangeConstant_pos hδ hB.le hL hD,?_⟩
  intro W k hw₀ hk hkw q hq hqδ H F hH hF hLip hFG hGF
  let ℓ := k+1
  let N : ℝ := (W*ℓ:ℕ)
  let u := D*Real.log N
  let T := gibbsIncrementEnergyThreshold ℓ δ W L u
  let R := logMassScale C W ℓ
  let ν := pinnedIncrementMeasure k
  let G := gibbsWeight q W H
  let Z := ∫⁻ y,G y ∂ν
  let a := ENNReal.ofReal (N^P)
  let b := ENNReal.ofReal (2*Real.exp (-u))
  let S := incrementCube ℓ η₁
  let A : Set (RingIncrements ℓ) := {y | ∃ i j,R<ringLogMassDiff y i j}
  let Big : Set (RingIncrements ℓ) := {y | (∀ i,|y.val i|≤η₁) ∧ T<∑ i,y.val i^2}
  let Good : Set (RingIncrements ℓ) := {y |
    (∀ i,|y.val i|≤1) ∧ (∑ i,y.val i^2)≤T ∧ ∃ i j,R<ringLogMassDiff y i j}
  have hℓ : 0<ℓ := Nat.succ_pos k
  have hw : 4≤W := hW₀.trans hw₀
  have hW : (0:ℝ)<W := by exact_mod_cast (by omega : 0<W)
  have hq₁ : q≤1 := by linarith
  have hlog : 1≤Real.log N := one_le_log_matrixSize hw hℓ
  have hu : 0≤u := mul_nonneg hD.le (zero_le_one.trans hlog)
  have hLogTwo : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hT : 0≤T := by unfold T gibbsIncrementEnergyThreshold; positivity
  have hR := gibbsEnergyBondBound_le_logMassScale hδ hB.le hL hD.le hℓ hkw hlog
  have hR₁ : gibbsIncrementRadius δ W L u≤1 := (hSmall W ℓ hw₀ hℓ hkw).trans hηU
  have hsmall : 2*(2*L/W+Real.sqrt (28*u/W))≤1/4 := by
    have h := (div_le_iff₀ hδ).mp hR₁
    change 1000*(2*L/W+Real.sqrt (28*u/W))≤1*δ at h
    linarith only [h,hδ']
  have hExit : (∫⁻ y in Sᶜ,G y ∂ν)≤((ℓ:ℝ≥0∞)*b)*Z := by
    refine (lintegral_mono_set ?_).trans
      (gibbs_increment_maxTail_le hδ hq hqδ hW hL (by omega) ν hH hLip hu hsmall)
    intro y hy
    change ¬∀ i,|y.val i|≤η₁ at hy
    push Not at hy
    obtain ⟨i,hi⟩ := hy
    exact ⟨i,(hSmall W ℓ hw₀ hℓ hkw).trans_lt hi⟩
  have hBig : (∫⁻ y in Big,G y ∂ν)≤ENNReal.ofReal (Real.exp (-u))*Z :=
    gibbsIncrementEnergyTail_le hδ hW hL
      (fun x v hx ↦ hCurv q hq hqδ ℓ x v (fun i ↦ (hx i).trans hηC)) hH hLip
  have hGood : (∫⁻ y in Good,G y ∂ν)≤((ℓ:ℝ≥0∞)*b)*Z :=
    gibbs_logMassRange_with_energy_le hℓ hq hδ hδ' hqδ hW hL hB.le hT hu hR (hErr q hq hq₁) ν hH hLip
  have hA : A⊆Sᶜ ∪ (Big ∪ Good) := by
    intro y hy
    by_cases hs : y∈S
    · have hs' : ∀ i,|y.val i|≤η₁ := hs
      by_cases hLarge : T<∑ i,y.val i^2
      · exact Or.inr (Or.inl ⟨hs',hLarge⟩)
      · exact Or.inr (Or.inr ⟨fun i ↦ (hs' i).trans hηU,le_of_not_gt hLarge,hy⟩)
    · exact Or.inl hs
  have hℓ₁ : (1:ℝ≥0∞)≤(ℓ:ℝ≥0∞) := by exact_mod_cast hℓ
  have hBig' : (∫⁻ y in Big,G y ∂ν)≤((ℓ:ℝ≥0∞)*b)*Z := by
    apply hBig.trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    have hb : ENNReal.ofReal (Real.exp (-u))≤b :=
      ENNReal.ofReal_le_ofReal (by linarith only [Real.exp_pos (-u)])
    exact hb.trans (by simpa only [one_mul] using (mul_le_mul' hℓ₁ (le_refl b)))
  let x := ENNReal.ofReal (2*(ℓ:ℝ))
  have hx : x=2*(ℓ:ℝ≥0∞) := by
    unfold x
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
  have hRef : (∫⁻ y in A,G y ∂ν)≤(2*x*b)*Z := by
    calc
      _ ≤ ∫⁻ y in Sᶜ ∪ (Big ∪ Good),G y ∂ν := lintegral_mono_set hA
      _ ≤ (∫⁻ y in Sᶜ,G y ∂ν)+(∫⁻ y in Big,G y ∂ν)+(∫⁻ y in Good,G y ∂ν) := by
        rw [add_assoc]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
      _ ≤ ((ℓ:ℝ≥0∞)*b)*Z+((ℓ:ℝ≥0∞)*b)*Z+((ℓ:ℝ≥0∞)*b)*Z := add_le_add (add_le_add hExit hBig') hGood
      _ = 3*(ℓ:ℝ≥0∞)*b*Z := by ring
      _ ≤ _ := by rw [hx]; ring_nf; gcongr; norm_num
  have hN : 4≤N := by
    unfold N
    exact_mod_cast hw.trans (Nat.le_mul_of_pos_right W hℓ)
  have hℓN : (ℓ:ℝ)≤N := by
    unfold N
    exact_mod_cast Nat.le_mul_of_pos_left ℓ (by omega : 0<W)
  have hTwoℓN : 2*(ℓ:ℝ)≤N := by
    unfold N
    exact_mod_cast Nat.mul_le_mul_right ℓ (by omega : 2≤W)
  have hExitHalf : (∫⁻ y in Sᶜ,G y ∂ν)≤(2:ℝ≥0∞)⁻¹*Z := by
    apply hExit.trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    rw [← ENNReal.ofReal_natCast ℓ]
    exact gibbsComparison_exit_factor_le_half hN (by positivity) hℓN (by dsimp [D]; linarith)
  have hFin : Z≠⊤ := by
    have hLG : L<(W:ℝ)/2 := hL₀.trans_le (by gcongr)
    exact gibbsWeight_lintegral_ne_top k hq hq₁ hW.le hLG hH hLip
  have hCompare (y : RingIncrements ℓ) (hy : y∈S) : G y≤a*F y :=
    hGF y (fun i ↦ (hy i).trans hηP)
  refine (lintegral_tail_le_of_local_comparison ν hF (measurable_gibbsWeight q W hH)
    (measurableSet_incrementCube _ _) hFG hCompare hFin hExitHalf hRef).trans ?_
  apply mul_le_mul_of_nonneg_right _ zero_le
  change 2*a*a*(2*x*b)≤_
  exact gibbsComparison_factor_le hN (by positivity) hTwoℓN rfl

end NHBandPoisson
