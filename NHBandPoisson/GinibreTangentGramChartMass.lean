module

public import NHBandPoisson.GinibreDenseGramOrbital

/-! The restricted true tangent law loses vanishing mass at the
original positive Gram chart under the wide-band scaling. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 10500000 in
theorem exists_ginibreTangentGramChart_compl_mass_le
    {δ r : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hr : 0<r) (k : ℕ) :
    ∃ (W₀ : ℕ) (η C : ℝ),0<η ∧ 0<C ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤η →
      ∀ {q : ℝ},0≤q → q≤1-δ →
      let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
      IsProbabilityMeasure μ ∧
      μ.real (ginibreTangentGramIncrementChart k l r)ᶜ≤C*(W:ℝ)⁻¹ := by
  obtain ⟨W₁,η₁,hη₁,H⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  let a := δ/24
  let d := (k+1)*(k+1)
  let t := (schurScalarCoercivityConstant/2)*min (r^2) r
  let R := ginibreFrameTailRate (k+1) a+(d:ℝ)*Real.log 2
  let B := 1+|R|
  let b := δ*t/4
  let η := min η₁ (b/B)
  obtain ⟨W₂,hW₂⟩ := exists_nat_ge (24*(2*((k+1:ℕ):ℝ)+1)/δ)
  have ha : 0<a := by unfold a; positivity
  have ht : 0<t := mul_pos (half_pos schurScalarCoercivityConstant_pos)
    (lt_min (pow_pos hr 2) hr)
  have hB : 0<B := by unfold B; positivity
  have hb : 0<b := by unfold b; positivity
  have hR : R≤B := (le_abs_self _).trans (by unfold B; linarith)
  have hW₂' : 24*(2*((k+1:ℕ):ℝ)+1)≤δ*(W₂:ℝ) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp hW₂
  refine ⟨max W₁ W₂,η,2*b⁻¹,lt_min hη₁ (div_pos hb hB),by positivity,?_⟩
  intro l W hL hWidth hW hh q hq hBulk μ
  obtain ⟨hMass,hTop⟩ := H hL ((le_max_left _ _).trans hWidth) hW
    (hh.trans (min_le_left _ _)) hq hBulk
  let μ₀ := ginibreFrameTrueTangentMeasure k l W q
  have hMass' : μ₀ univ≠0 := ((by norm_num : (0:ℝ≥0∞)<(2:ℝ≥0∞)⁻¹).trans_le hMass).ne'
  refine ⟨isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure hMass' hTop,?_⟩
  let S := (ginibreTangentGramIncrementChart k l r)ᶜ
  let w := ⌊δ*(W:ℝ)/12⌋₊
  let c := δ*(W:ℝ)/2
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hBig : 24*(2*((k+1:ℕ):ℝ)+1)≤δ*(W:ℝ) :=
    hW₂'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (le_max_right W₁ W₂).trans hWidth) hδ.le)
  have hWup : (w:ℝ)≤δ*(W:ℝ)/12 := Nat.floor_le (by positivity)
  have hWlo : δ*(W:ℝ)/12<(w:ℝ)+1 := Nat.lt_floor_add_one _
  have hAW : a*(W:ℝ)≤w := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]
  have hKW : 2*(k+1)≤w := by
    exact_mod_cast (show 2*((k+1:ℕ):ℝ)≤(w:ℝ) by unfold a at hAW; linarith)
  have hWc : ((6*w:ℕ):ℝ)+c≤(1-q)*W := by
    have h := mul_le_mul_of_nonneg_right (show δ≤1-q by linarith) hW'.le
    push_cast
    unfold c
    linarith
  let D := ginibreTangentFourierDeterminant l q
  let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
  let z := G*(Real.sqrt D)⁻¹^d
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  let E := Real.exp (-c*t+(l:ℝ)*ginibreFrameTailRate (k+1) a)
  have hS : S=(fun x ↦ ginibreNormalizeSchurMassField
      (anchoredConeField (ginibreFrameClosedAnchoredReadout x))) ⁻¹' (ginibreGramIncrementChart k l r)ᶜ :=
    rfl
  have hTail : Z*μ₀ S≤ENNReal.ofReal (G*E) := by
    rw [hS]
    exact ginibreFrameTrueLikelihood_offNormalizedGramChart_le W w hW (by omega) hKW ha hAW hq
      hδ hδ' hBulk (by unfold c; positivity) hr.le hWc
  have hD : 0<D := ginibreTangentFourierDeterminant_pos hq hδ hδ' hBulk l
  have hG : 0<G := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW
  have hz : 0<z := by unfold z; positivity
  have hZ : Z=ENNReal.ofReal z :=
    ginibreFrameTangentFreePartition_eq_fourierNormalization (k+1) l W hq hδ hδ' hBulk hW
  have hSqrt : Real.sqrt D≤(2:ℝ)^l := by
    refine (Real.sqrt_le_sqrt (ginibreTangentFourierDeterminant_le hq hδ hBulk l)).trans_eq ?_
    rw [show (4:ℝ)^l=((2:ℝ)^l)^2 by rw [pow_two,← mul_pow]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hDP : (Real.sqrt D)^d≤Real.exp ((l:ℝ)*((d:ℝ)*Real.log 2)) := by
    apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt _).trans_eq
    calc
      _ = (Real.exp (Real.log 2))^(l*d) := by
        rw [Real.exp_log (by norm_num : (0:ℝ)<2),pow_mul _ l d]
      _ = _ := by rw [← Real.exp_nat_mul,Nat.cast_mul,mul_assoc]
  have hMul : z*(Real.sqrt D)^d=G := by
    unfold z
    rw [mul_assoc,← mul_pow,inv_mul_cancel₀ (Real.sqrt_pos.2 hD).ne',one_pow,mul_one]
  have hRatio : (l+1:ℝ)≤(b/B)*(W:ℝ) :=
    (div_le_iff₀ hW').mp (hh.trans (min_le_right _ _))
  have hLR : (l:ℝ)*R≤b*(W:ℝ) := calc
    _ ≤ (l:ℝ)*B := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
    _ ≤ (l+1:ℝ)*B := mul_le_mul_of_nonneg_right (by linarith) hB.le
    _ ≤ (b/B)*(W:ℝ)*B := mul_le_mul_of_nonneg_right hRatio hB.le
    _ = _ := by field_simp
  have hExp : E*(Real.sqrt D)^d≤b⁻¹*(W:ℝ)⁻¹ := by
    have h₀ : E*(Real.sqrt D)^d≤Real.exp (-c*t+(l:ℝ)*R) := by
      unfold E R
      rw [mul_add,← add_assoc,Real.exp_add (-c*t+(l:ℝ)*ginibreFrameTailRate (k+1) a)]
      exact mul_le_mul_of_nonneg_left hDP (Real.exp_nonneg _)
    have h₁ : -c*t+(l:ℝ)*R≤-(b*(W:ℝ)) := by unfold b c at *; nlinarith only [hLR]
    refine (h₀.trans (Real.exp_le_exp.mpr h₁)).trans ?_
    rw [Real.exp_neg,← mul_inv]
    exact (inv_le_inv₀ (Real.exp_pos _) (mul_pos hb hW')).mpr (by linarith [Real.add_one_le_exp (b*W)])
  have hBound : G*E≤z*(b⁻¹*(W:ℝ)⁻¹) := by
    rw [← hMul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_comm _ E).le.trans hExp) hz.le
  have hAbs : μ₀.real S≤b⁻¹*(W:ℝ)⁻¹ := by
    have h₀ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail
    rw [hZ,ENNReal.toReal_mul,ENNReal.toReal_ofReal hz.le,
      ENNReal.toReal_ofReal (by unfold E; positivity)] at h₀
    exact (mul_le_mul_iff_of_pos_left hz).mp (h₀.trans hBound)
  have hInv : (μ₀ univ)⁻¹≤2 := (ENNReal.inv_le_inv.mpr hMass).trans_eq (inv_inv _)
  change ((μ₀ univ)⁻¹ • μ₀).real S≤_
  rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  exact (mul_le_mul (ENNReal.toReal_mono (by norm_num) hInv) hAbs
    ENNReal.toReal_nonneg (show 0≤(2:ℝ≥0∞).toReal from ENNReal.toReal_nonneg)).trans_eq (by
      simp only [ENNReal.toReal_ofNat,mul_assoc])

set_option maxHeartbeats 7200000 in
theorem exists_ginibreGramWishartReferenceMass_sub_one_le
    {δ r d : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hr : 0<r) (hd : 0<d) (k : ℕ) :
    ∃ (W₀ : ℕ) (η C : ℝ),0<η ∧ 0<C ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤η →
      ∀ {q : ℝ},0≤q → q≤1-δ →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict
        (ginibreTangentGramIncrementChart k l r)
      let ν := (Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube (k:=k) (l:=l) d)
      |(μ.prod ν).real univ-1|≤C*((l+1:ℝ)/W) := by
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_ginibreTangentGramChart_compl_mass_le hδ hδ' hr k
  obtain ⟨D,hD,HW⟩ := exists_measure_ginibreScalarWishartTube_compl_le k hd
  refine ⟨W₀,η,C+D,hη,add_pos hC hD,?_⟩
  intro l W hL hW₀ hW hh q hq hBulk μ ν
  let A := ginibreTangentGramIncrementChart k l r
  let B := ginibreScalarWishartTube (k:=k) (l:=l) d
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure k l W q
  let ν₀ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  obtain ⟨hμ₀,hTail⟩ := H hL hW₀ hW hh hq hBulk
  let _ : IsProbabilityMeasure μ₀ := hμ₀
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsProbabilityMeasure ν₀ := by unfold ν₀; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  let a := μ.real univ
  let b := ν.real univ
  have ha : a=μ₀.real A := by
    unfold a μ Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hb : b=ν₀.real B := by
    unfold b ν Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hA := probReal_compl_eq_one_sub (μ:=μ₀) (measurableSet_ginibreTangentGramIncrementChart k l r)
  have hB := probReal_compl_eq_one_sub (μ:=ν₀) (measurableSet_ginibreScalarWishartTube d)
  have hC₀ : 1-a≤C*(W:ℝ)⁻¹ := by rw [ha,← hA]; exact hTail
  have hD₀ : 1-b≤D*((l+1:ℝ)/W) := by
    have h := HW l W hW
    change ν₀ Bᶜ≤_ at h
    rw [hb,← hB]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by
      rw [ofReal_measureReal (measure_ne_top ν₀ _)]
      exact h)
  have ha₁ : a≤1 := by rw [ha,← probReal_univ (μ:=μ₀)]; exact measureReal_mono (subset_univ _)
  have hb₁ : b≤1 := by rw [hb,← probReal_univ (μ:=ν₀)]; exact measureReal_mono (subset_univ _)
  have hReal : (μ.prod ν).real univ=a*b := by
    unfold a b Measure.real
    rw [← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
  have ha₀ : 0≤a := measureReal_nonneg
  have hb₀ : 0≤b := measureReal_nonneg
  have hOne : a*b≤1 := (mul_le_mul ha₁ hb₁ hb₀ zero_le_one).trans_eq (one_mul _)
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hInv : (W:ℝ)⁻¹≤(l+1:ℝ)/W := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg l)) hW'.le
  rw [hReal,abs_of_nonpos (sub_nonpos.mpr hOne),neg_sub]
  calc
    1-a*b = (1-a)+a*(1-b) := by ring
    _ ≤ (1-a)+(1-b) :=
      add_le_add le_rfl (mul_le_of_le_one_left (sub_nonneg.mpr hb₁) ha₁)
    _ ≤ C*((l+1:ℝ)/W)+D*((l+1:ℝ)/W) :=
      add_le_add (hC₀.trans (mul_le_mul_of_nonneg_left hInv hC.le)) hD₀
    _ = _ := (add_mul _ _ _).symm

end NHBandPoisson
