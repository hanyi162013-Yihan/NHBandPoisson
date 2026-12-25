module

public import NHBandPoisson.RingFlatScoreBounds
public import NHBandPoisson.GibbsIncrementEnergyTail

/-! On the small cube with bounded squared increment norm, the
score test yields a sharp bound on the log-mass range. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

noncomputable def gibbsEnergyBondBound (ℓ : ℕ) (δ B W L T u : ℝ) : ℝ :=
  (B*T+L*(ℓ:ℝ)/W+Real.sqrt (28*(ℓ:ℝ)*u/W))/(2*δ/9)

private theorem gibbs_bondSumTail_with_energy_le {q δ B W L T u : ℝ}
    {ℓ : ℕ} (hℓ : 0<ℓ) (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hqδ : q≤1-δ)
    (hW : 0<W) (hL : 0≤L) (hB : 0≤B) (hT : 0≤T) (hu : 0≤u)
    (hError : ∀ y : Fin ℓ → ℝ, (∀ j,|y j|≤1) →
      (∑ i,|periodicScore q y i-flatScoreLinear q ℓ y i|)≤B*∑ i,y i^2)
    (μ : Measure (RingIncrements ℓ)) [Measure.IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z,H y-H z≤L*∑ i,|y.val i-z.val i|)
    (s : Finset (Fin ℓ)) :
    (∫⁻ y in {y : RingIncrements ℓ |
      (∀ j,|y.val j|≤1) ∧ (∑ i,y.val i^2)≤T ∧
        gibbsEnergyBondBound ℓ δ B W L T u < |∑ i∈s,y.val i|},
      gibbsWeight q W H y ∂μ)≤
      ENNReal.ofReal (2*Real.exp (-u))*∫⁻ y,gibbsWeight q W H y ∂μ := by
  obtain ⟨v,hTest,hNorm,hInf⟩ := exists_flatScoreDirection_for_sum_bounded hq hδ hδ' hqδ hℓ s
  let c := 2*δ/9
  let Q := ∑ i,v.val i^2
  let R := gibbsEnergyBondBound ℓ δ B W L T u
  have hc : 0<c := by dsimp [c]; positivity
  have hQ₀ : 0≤Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ : Q≤(ℓ:ℝ)/c^2 := by
    have hCard : (s.card:ℝ)≤ℓ := by exact_mod_cast s.card_le_univ.trans_eq (Fintype.card_fin ℓ)
    exact hNorm.trans (div_le_div_of_nonneg_right hCard (sq_nonneg c))
  have h₁ : (∑ i,|v.val i|)≤(ℓ:ℝ)/c := calc
    _ ≤ ∑ _i : Fin ℓ,1/c := Finset.sum_le_sum fun i _ ↦ hInf i
    _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
  have hR : 0≤R := by unfold R gibbsEnergyBondBound; positivity
  let A : Set (RingIncrements ℓ) := {y | (∀ j,|y.val j|≤1) ∧
    (∑ i,y.val i^2)≤T ∧ R < |∑ i∈s,y.val i|}
  change (∫⁻ y in A,gibbsWeight q W H y ∂μ)≤_
  by_cases hZero : Q=0
  · have hv (i : Fin ℓ) : v.val i=0 := by
      have h := Finset.single_le_sum (f := fun j ↦ v.val j^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      change v.val i^2≤Q at h
      rw [hZero] at h
      nlinarith
    have hA : A=∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have he : (∑ i∈s,y.val i)=0 := by rw [← hTest y]; simp [hv]
      exact (not_lt_of_ge hR) (by simpa [he] using hy.2.2)
    simp [hA]
  · have hPos : 0<Q := lt_of_le_of_ne hQ₀ (Ne.symm hZero)
    refine (lintegral_mono_set ?_).trans
      (gibbs_score_absTail_le hq (by linarith) hW μ hH hLip v hPos hu)
    intro y hy
    have hSub : scoreAlong q v y-(∑ i∈s,y.val i)=
        ∑ i,v.val i*(periodicScore q y.val i-flatScoreLinear q ℓ y.val i) := by
      rw [← hTest y,scoreAlong,← Finset.sum_sub_distrib]
      simp only [mul_sub]
    have hErr : |scoreAlong q v y-(∑ i∈s,y.val i)|≤B*T/c := calc
      _ ≤ ∑ i,|v.val i*(periodicScore q y.val i-flatScoreLinear q ℓ y.val i)| := by
        rw [hSub]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i,(1/c)*|periodicScore q y.val i-flatScoreLinear q ℓ y.val i| := by
        simp only [abs_mul]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hInf i) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum,one_div,mul_comm,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          ((hError y.val hy.1).trans (mul_le_mul_of_nonneg_left hy.2.1 hB)) hc.le
    have hSum : |∑ i∈s,y.val i|≤|scoreAlong q v y|+B*T/c := by
      have h := abs_sub_le (∑ i∈s,y.val i) (scoreAlong q v y) (0:ℝ)
      simp only [sub_zero] at h
      rw [abs_sub_comm (∑ i∈s,y.val i)] at h
      linarith only [h,hErr]
    have hL' : L*(∑ i,|v.val i|)/W≤(L*(ℓ:ℝ)/W)/c := by
      calc
        _ ≤ L*((ℓ:ℝ)/c)/W := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hL) hW.le
        _ = _ := by ring
    have hSqrt : Real.sqrt (28*Q*u/W)≤Real.sqrt (28*(ℓ:ℝ)*u/W)/c := by
      calc
        _ ≤ Real.sqrt (28*((ℓ:ℝ)/c^2)*u/W) := Real.sqrt_le_sqrt (by gcongr)
        _ = _ := by
          rw [show 28*((ℓ:ℝ)/c^2)*u/W=(28*(ℓ:ℝ)*u/W)/c^2 by ring,
            Real.sqrt_div (by positivity),Real.sqrt_sq hc.le]
    have hBad : R < |∑ i∈s,y.val i| := hy.2.2
    change L*(∑ i,|v.val i|)/W+Real.sqrt (28*Q*u/W) < |scoreAlong q v y|
    unfold R gibbsEnergyBondBound at hBad
    rw [add_div,add_div] at hBad
    change _/c+_ /c+_ /c < _ at hBad
    linarith only [hBad,hSum,hL',hSqrt]

theorem gibbs_logMassRange_with_energy_le {q δ B W L T u R : ℝ}
    {ℓ : ℕ} (hℓ : 0<ℓ) (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hqδ : q≤1-δ)
    (hW : 0<W) (hL : 0≤L) (hB : 0≤B) (hT : 0≤T) (hu : 0≤u)
    (hR : 2*gibbsEnergyBondBound ℓ δ B W L T u≤R)
    (hError : ∀ y : Fin ℓ → ℝ, (∀ j,|y j|≤1) →
      (∑ i,|periodicScore q y i-flatScoreLinear q ℓ y i|)≤B*∑ i,y i^2)
    (μ : Measure (RingIncrements ℓ)) [Measure.IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z,H y-H z≤L*∑ i,|y.val i-z.val i|) :
    (∫⁻ y in {y : RingIncrements ℓ | (∀ j,|y.val j|≤1) ∧
      (∑ i,y.val i^2)≤T ∧ ∃ a b,R<ringLogMassDiff y a b},gibbsWeight q W H y ∂μ)≤
      (ℓ:ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-u))*∫⁻ y,gibbsWeight q W H y ∂μ := by
  let B₀ := gibbsEnergyBondBound ℓ δ B W L T u
  let D (j : Fin ℓ) : Set (RingIncrements ℓ) := {y |
    (∀ i,|y.val i|≤1) ∧ (∑ i,y.val i^2)≤T ∧ B₀ < |∑ i∈prefixBonds j,y.val i|}
  let G := gibbsWeight q W H
  calc
    _ ≤ ∫⁻ y in ⋃ j,D j,G y ∂μ := by
      apply lintegral_mono_set
      rintro y ⟨hy,hT',a,b,hab⟩
      by_contra hn
      have hUpper (j : Fin ℓ) : |∑ i∈prefixBonds j,y.val i|≤B₀ := by
        apply le_of_not_gt
        intro hj
        exact hn (Set.mem_iUnion.mpr ⟨j,hy,hT',hj⟩)
      have h := (le_abs_self (ringLogMassDiff y a b)).trans
        (abs_sub_le (∑ i∈prefixBonds a,y.val i) 0 (∑ i∈prefixBonds b,y.val i))
      rw [sub_zero,zero_sub,abs_neg] at h
      change 2*B₀≤R at hR
      linarith only [hR,hab,h,hUpper a,hUpper b]
    _ ≤ ∑' j,∫⁻ y in D j,G y ∂μ := lintegral_iUnion_le D G
    _ ≤ ∑' _j : Fin ℓ,ENNReal.ofReal (2*Real.exp (-u))*∫⁻ y,G y ∂μ := by
      apply ENNReal.tsum_le_tsum
      intro j
      exact gibbs_bondSumTail_with_energy_le hℓ hq hδ hδ' hqδ hW hL hB hT hu hError μ hH hLip (prefixBonds j)
    _ = _ := by rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end NHBandPoisson
