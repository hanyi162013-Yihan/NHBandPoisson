module

public import NHBandPoisson.GibbsFiniteness

/-! A lower bound from the unit log-profile cube and a global upper
bound control the Gibbs partition function on the critical scale. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem abs_pinnedProfile_le_sum_abs_increments (k : ℕ) (x : Fin k → ℝ) (i : Fin k) :
    |x i| ≤ ∑ j, |(pinnedIncrementEquiv k x).val j| := by
  have h : (∑ j ∈ prefixBonds i.succ, (pinnedIncrementEquiv k x).val j) = x i := by
    rw [pinnedIncrementEquiv_val,sum_prefixBonds_logMassIncrements]
    simp
  rw [← h]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _))

theorem localEnergy_le_of_abs_le_one {q x y : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    localEnergy q x y ≤ 3+2*Real.exp 1 := by
  let D := neighborhoodRatio x y
  have hD : 0 < D := neighborhoodRatio_pos _ _
  have hD₁ : 1 ≤ D := one_le_neighborhoodRatio _ _
  have hD₂ : D ≤ 1+2*Real.exp 1 := by
    have h₁ := Real.exp_le_exp.mpr (neg_le.mpr (abs_le.mp hx).1)
    have h₂ := Real.exp_le_exp.mpr (abs_le.mp hy).2
    unfold D neighborhoodRatio
    linarith only [h₁,h₂]
  have hLog := Real.log_le_sub_one_of_pos (show 0 < D/3 by positivity)
  have hRat : 3/D ≤ 3 := (div_le_iff₀ hD).mpr (by linarith only [hD₁])
  have hQ := mul_le_mul_of_nonneg_left (show 3/D-1 ≤ 2 by linarith only [hRat]) hq
  have hExp := Real.exp_nonneg 1
  change Real.log (D/3)+q*(3/D-1) ≤ _
  linarith only [hLog,hD₂,hQ,hq',hExp]

theorem periodicEnergy_le_of_cube_one {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {L : ℕ} (x : Fin L → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    periodicEnergy q x ≤ (L:ℝ)*(3+2*Real.exp 1) := by
  unfold periodicEnergy
  refine (Finset.sum_le_sum (fun i _ ↦ localEnergy_le_of_abs_le_one hq hq' (hx _) (hx i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem lintegral_gibbsWeight_ge_of_unitProfileCube (k : ℕ) {q W M : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hW : 0 ≤ W) (hM : 0 ≤ M) (hMW : M ≤ W)
    {H : RingIncrements (k+1) → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y-H z ≤ M*∑ i, |y.val i-z.val i|) :
    ENNReal.ofReal (Real.exp (H 0-W*((k+1:ℕ):ℝ)*(4+2*Real.exp 1))) ≤
      ∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k := by
  let I := Set.Icc (0 : Fin k → ℝ) (fun _ ↦ (1:ℝ))
  have hI : MeasurableSet I := measurableSet_Icc
  have hVol : volume I = 1 := by
    simp [I,Real.volume_Icc_pi]
  let A := ENNReal.ofReal (Real.exp (H 0-W*((k+1:ℕ):ℝ)*(4+2*Real.exp 1)))
  let G (x : Fin k → ℝ) := gibbsWeight q W H (pinnedIncrementEquiv k x)
  rw [lintegral_pinnedIncrementMeasure (measurable_gibbsWeight q W hH)]
  change A ≤ ∫⁻ x, G x
  have hPoint (x : Fin k → ℝ) (hx : x ∈ I) : A ≤ G x := by
    let y := pinnedIncrementEquiv k x
    have hh (i : Fin (k+1)) : 0 ≤ pinnedRealProfile x i ∧ pinnedRealProfile x i ≤ 1 := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [pinnedRealProfile_at_zero]
        exact ⟨le_rfl,zero_le_one⟩
      · rw [pinnedRealProfile_succ]
        exact ⟨hx.1 j,hx.2 j⟩
    have hy (i : Fin (k+1)) : |y.val i| ≤ 1 := by
      change |(pinnedIncrementEquiv k x).val i| ≤ _
      rw [pinnedIncrementEquiv_val,logMassIncrements]
      exact abs_le.mpr ⟨by linarith only [(hh (finRotate _ i)).1,(hh i).2],
        by linarith only [(hh (finRotate _ i)).2,(hh i).1]⟩
    have hSum : (∑ i, |y.val i|) ≤ ((k+1:ℕ):ℝ) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hy i)
    have hE := mul_le_mul_of_nonneg_left (periodicEnergy_le_of_cube_one hq hq' y.val hy) hW
    have h₁ := hLip 0 y
    simp only [Submodule.coe_zero,Pi.zero_apply,zero_sub,abs_neg] at h₁
    have h₂ := (mul_le_mul_of_nonneg_left hSum hM).trans
      (mul_le_mul_of_nonneg_right hMW (Nat.cast_nonneg _))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    change H 0-W*((k+1:ℕ):ℝ)*(4+2*Real.exp 1) ≤ -W*periodicEnergy q y.val+H y
    nlinarith only [h₁,h₂,hE]
  calc
    A = ∫⁻ _x in I, A := by rw [setLIntegral_const,hVol,mul_one]
    _ ≤ ∫⁻ x in I, G x := setLIntegral_mono' hI hPoint
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem lintegral_exp_neg_abs_sum_eq_pow (k : ℕ) (a : ℝ) :
    (∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (-(a*∑ i, |x i|)))) =
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(a*|t|))))^k := by
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-(a*|t|)))
  have hf : Measurable f := by unfold f; fun_prop
  have he (x : Fin k → ℝ) : ENNReal.ofReal (Real.exp (-(a*∑ i, |x i|))) = ∏ i, f (x i) := by
    rw [← neg_mul,Finset.mul_sum,Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
    simp only [f,neg_mul]
  simp_rw [he,lintegral_pi_prod (fun _ : Fin k ↦ f) (fun _ ↦ hf),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem exists_lintegral_gibbsWeight_le_of_bounded_ratio {A : ℝ} (hA : 0 < A) :
    ∃ B ≥ (0:ℝ), ∀ (k : ℕ) {q W M : ℝ}, 0 ≤ q → q ≤ 1 → 0 < W →
      0 ≤ M → M ≤ 3*W/8 → ((k+1:ℕ):ℝ)/W ≤ A →
      ∀ {H : RingIncrements (k+1) → ℝ}, Measurable H →
        (∀ y z, H y-H z ≤ M*∑ i, |y.val i-z.val i|) →
        (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≤
          ENNReal.ofReal (Real.exp (H 0+W*((k+1:ℕ):ℝ)*(Real.log 3+1)+B*((k+1:ℕ):ℝ))) := by
  let a := (8*A)⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  let D := ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(a*|t|)))
  let B := D.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hD : D ≠ ∞ := by
    have h := lintegral_exp_neg_abs_sum_ne_top 1 ha
    rw [lintegral_exp_neg_abs_sum_eq_pow,pow_one] at h
    exact h
  have hDb : D ≤ ENNReal.ofReal (Real.exp B) := by
    calc
      D = ENNReal.ofReal B := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp B))
  refine ⟨B,hB,?_⟩
  intro k q W M hq hq' hW hM hMW hRatio H hH hLip
  let L := k+1
  let C := H 0+W*(L:ℝ)*(Real.log 3+1)
  let f (x : Fin k → ℝ) := ENNReal.ofReal (Real.exp (-(a*∑ i, |x i|)))
  have hf : Measurable f := by unfold f; fun_prop
  have hR (x : Fin k → ℝ) : gibbsWeight q W H (pinnedIncrementEquiv k x) ≤
      ENNReal.ofReal (Real.exp C)*f x := by
    let y := pinnedIncrementEquiv k x
    let S := ∑ i, |y.val i|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hAbs : (∑ i, |x i|) ≤ (L:ℝ)*S := by
      calc
        _ ≤ ∑ _i : Fin k, S := Finset.sum_le_sum fun i _ ↦ abs_pinnedProfile_le_sum_abs_increments k x i
        _ = (k:ℝ)*S := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [L]; norm_num) hS
    have hWL : (L:ℝ) ≤ A*W := (div_le_iff₀ hW).mp hRatio
    have haL : a*(L:ℝ) ≤ W/8 := by
      change (8*A)⁻¹*(L:ℝ) ≤ W/8
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ (by positivity : 0 < 8*A)).mpr
      exact hWL.trans_eq (by ring)
    have hScale : a*(∑ i, |x i|) ≤ (W/8)*S := (mul_le_mul_of_nonneg_left hAbs ha.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right haL hS)
    have hLip₀ := hLip y 0
    simp only [Submodule.coe_zero,Pi.zero_apply,sub_zero] at hLip₀
    have hMS := mul_le_mul_of_nonneg_right hMW hS
    have hE := mul_le_mul_of_nonneg_left (periodicEnergy_lower hq hq' y.val) hW.le
    change W*(S/2-(L:ℝ)*(Real.log 3+1)) ≤ W*periodicEnergy q y.val at hE
    change H y-H 0 ≤ M*S at hLip₀
    unfold gibbsWeight f
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    change -W*periodicEnergy q y.val+H y ≤ C-(a*∑ i, |x i|)
    dsimp only [C]
    nlinarith only [hE,hLip₀,hMS,hScale]
  rw [lintegral_pinnedIncrementMeasure (measurable_gibbsWeight q W hH)]
  refine (lintegral_mono hR).trans ?_
  rw [lintegral_const_mul _ hf,show (∫⁻ x, f x) = D^k from lintegral_exp_neg_abs_sum_eq_pow k a]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left' hDb k) zero_le).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg B),← Real.exp_nat_mul,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  dsimp only [C,L]
  push_cast
  linarith only [hB]

end NHBandPoisson
