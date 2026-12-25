module

public import NHBandPoisson.GibbsGlobalPartitionBounds
public import NHBandPoisson.PinnedRingGibbsQuadraticComparison

/-! A rough global exponential moment controls increments outside
the polynomial cutoffs used for the local Gaussian comparison. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def ringIncrementAbsSum {L : ℕ} (y : RingIncrements L) : ℝ := ∑ i, |y.val i|

theorem continuous_ringIncrementAbsSum {L : ℕ} : Continuous (ringIncrementAbsSum (L := L)) :=
  continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_subtype_val).abs

theorem ringIncrementAbsSum_nonneg {L : ℕ} (y : RingIncrements L) : 0 ≤ ringIncrementAbsSum y :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem ringIncrementAbsSum_zero (L : ℕ) : ringIncrementAbsSum (0:RingIncrements L) = 0 := by
  simp [ringIncrementAbsSum]

theorem ringIncrementAbsSum_sub_le {L : ℕ} (y z : RingIncrements L) :
    ringIncrementAbsSum y-ringIncrementAbsSum z ≤ ∑ i, |y.val i-z.val i| := by
  unfold ringIncrementAbsSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_abs_le_abs_sub _ _

theorem toMeasure_pinnedRingGibbsProbabilityLaw_eq_inv_smul (k : ℕ) (q W : ℝ)
    (H : RingIncrements (k+1) → ℝ)
    (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞)
    (hPos : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ 0) :
    (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1))) =
      (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k)⁻¹ •
        (pinnedIncrementMeasure k).withDensity (gibbsWeight q W H) := by
  let μ := pinnedIncrementMeasure k
  let f := gibbsWeight q W H
  let Z := ∫⁻ y, f y ∂μ
  let M : FiniteMeasure (RingIncrements (k+1)) := ⟨μ.withDensity f,isFiniteMeasure_withDensity hFin⟩
  have hP : (Z⁻¹ • (M : Measure (RingIncrements (k+1)))) univ = 1 := by
    rw [Measure.smul_apply,smul_eq_mul]
    change Z⁻¹*(μ.withDensity f) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel hPos hFin
  let P : ProbabilityMeasure (RingIncrements (k+1)) := ⟨Z⁻¹ • (M : Measure (RingIncrements (k+1))),⟨hP⟩⟩
  exact congrArg ProbabilityMeasure.toMeasure (normalize_eq_of_probability_smul M P (c := Z⁻¹) rfl)

set_option maxHeartbeats 6500000 in
theorem exists_lintegral_exp_ringIncrementAbsSum_le_of_bounded_ratio {A : ℝ} (hA : 0 < A) :
    ∃ D ≥ (0:ℝ), ∀ (k : ℕ) {q W M : ℝ}, 0 ≤ q → q ≤ 1 → 1 ≤ W →
      0 ≤ M → M ≤ W/4 → ((k+1:ℕ):ℝ)/W ≤ A →
      ∀ {H : RingIncrements (k+1) → ℝ}, Measurable H →
        (∀ y z, H y-H z ≤ M*∑ i, |y.val i-z.val i|) →
        ∀ hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞,
        (∫⁻ y, ENNReal.ofReal (Real.exp ((W/8)*ringIncrementAbsSum y))
          ∂(pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))) ≤
          ENNReal.ofReal (Real.exp (D*W^2)) := by
  obtain ⟨B,hB,hUp⟩ := exists_lintegral_gibbsWeight_le_of_bounded_ratio hA
  let D := A*(Real.log 3+5+2*Real.exp 1+B)
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hD : 0 ≤ D := by positivity
  refine ⟨D,hD,?_⟩
  intro k q W M hq hq' hW hM hMW hRatio H hH hLip hFin
  let L := k+1
  let μ := pinnedIncrementMeasure k
  let f := gibbsWeight q W H
  let S := ringIncrementAbsSum (L := L)
  let J (y : RingIncrements L) := H y+(W/8)*S y
  let Z := ∫⁻ y, f y ∂μ
  let T := H 0-W*(L:ℝ)*(4+2*Real.exp 1)
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hW8 : 0 ≤ W/8 := by positivity
  have hMW' : M ≤ W := by linarith only [hW,hMW]
  have hLo : ENNReal.ofReal (Real.exp T) ≤ Z :=
    lintegral_gibbsWeight_ge_of_unitProfileCube k hq hq' hW₀.le hM hMW' hH hLip
  have hPos : Z ≠ 0 := ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hLo).ne'
  have hJ : Measurable J := hH.add (continuous_ringIncrementAbsSum.measurable.const_mul _)
  have hJLip (y z : RingIncrements L) :
      J y-J z ≤ (M+W/8)*∑ i, |y.val i-z.val i| := by
    have h := mul_le_mul_of_nonneg_left (ringIncrementAbsSum_sub_le y z) hW8
    dsimp only [J]
    change (W/8)*(S y-S z) ≤ (W/8)*(∑ i, |y.val i-z.val i|) at h
    linarith only [h,hLip y z]
  have hJ₀ : J 0 = H 0 := by simp only [J,S,ringIncrementAbsSum_zero,mul_zero,add_zero]
  have hJup := hUp k hq hq' hW₀ (add_nonneg hM hW8)
    (show M+W/8 ≤ 3*W/8 by linarith only [hMW]) hRatio hJ hJLip
  rw [hJ₀] at hJup
  let F (y : RingIncrements L) := ENNReal.ofReal (Real.exp ((W/8)*S y))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((continuous_ringIncrementAbsSum.measurable.const_mul _).exp)
  have hProd (y : RingIncrements L) : f y*F y = gibbsWeight q W J y := by
    unfold f F gibbsWeight J
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  change (∫⁻ y, F y ∂(pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements L))) ≤ _
  rw [toMeasure_pinnedRingGibbsProbabilityLaw_eq_inv_smul k q W H hFin hPos,
    lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _
      (measurable_gibbsWeight q W hH) hF,smul_eq_mul]
  change Z⁻¹*(∫⁻ y, f y*F y ∂μ) ≤ _
  simp_rw [hProd]
  have hInv : Z⁻¹ ≤ (ENNReal.ofReal (Real.exp T))⁻¹ := ENNReal.inv_le_inv.mpr hLo
  refine (mul_le_mul' hInv hJup).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg,← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hLL : (L:ℝ) ≤ A*W := (div_le_iff₀ hW₀).mp hRatio
  have hLA := mul_le_mul_of_nonneg_left hLL hW₀.le
  have hWBig : W ≤ W^2 := by nlinarith only [hW,mul_le_mul_of_nonneg_right hW hW₀.le]
  have hLB : (L:ℝ) ≤ A*W^2 := hLL.trans (mul_le_mul_of_nonneg_left hWBig hA.le)
  have hC : 0 ≤ Real.log 3+5+2*Real.exp 1 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hLA hC
  have h₂ := mul_le_mul_of_nonneg_left hLB hB
  change -(H 0-W*(L:ℝ)*(4+2*Real.exp 1))+
    (H 0+W*(L:ℝ)*(Real.log 3+1)+B*(L:ℝ)) ≤ A*(Real.log 3+5+2*Real.exp 1+B)*W^2
  linarith only [h₁,h₂]

set_option maxHeartbeats 6000000 in
theorem exists_pinnedRingGibbs_tail_scaledIncrement_pow_of_bounded_ratio {A : ℝ} (hA : 0 < A) :
    ∃ D ≥ (0:ℝ), ∀ (k : ℕ) {q W M : ℝ}, 0 ≤ q → q ≤ 1 → 16 ≤ W →
      0 ≤ M → M ≤ W/4 → ((k+1:ℕ):ℝ)/W ≤ A →
      ∀ {H : RingIncrements (k+1) → ℝ}, Measurable H →
        (∀ y z, H y-H z ≤ M*∑ i, |y.val i-z.val i|) →
        ∀ (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞)
          (j : Fin (k+1)) (p : ℕ),
        let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))
        let X (y : RingIncrements (k+1)) := |Real.sqrt W*y.val j|
        Integrable (fun y ↦ (X y)^p) P ∧
          (∫ y in {y | W^3 < X y}, (X y)^p ∂P) ≤ (p.factorial:ℝ)*W^p*Real.exp (D*W^2-W^3/16) := by
  obtain ⟨D,hD,hExp⟩ := exists_lintegral_exp_ringIncrementAbsSum_le_of_bounded_ratio hA
  refine ⟨D,hD,?_⟩
  intro k q W M hq hq' hW hM hMW hR H hH hLip hFin j p P X
  let K := (p.factorial:ℝ)*W^p
  let S := ringIncrementAbsSum (L := k+1)
  let F (y : RingIncrements (k+1)) := Real.exp ((W/8)*S y)
  let T : Set (RingIncrements (k+1)) := {y | W^3 < X y}
  have hW₁ : 1 ≤ W := (by norm_num : (1:ℝ) ≤ 16).trans hW
  have hW₀ : 0 < W := zero_lt_one.trans_le hW₁
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hXm : Measurable X := (((continuous_apply j).comp continuous_subtype_val).const_mul _).abs.measurable
  have hFm : Measurable F := (continuous_ringIncrementAbsSum.measurable.const_mul _).exp
  have hT : MeasurableSet T := measurableSet_lt measurable_const hXm
  have hE := hExp k hq hq' hW₁ hM hMW hR hH hLip hFin
  change (∫⁻ y, ENNReal.ofReal (F y) ∂P) ≤ _ at hE
  have hFI : Integrable F P :=
    ⟨hFm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
      (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  have hFint : (∫ y, F y ∂P) ≤ Real.exp (D*W^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hFI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hE
  have hXS (y : RingIncrements (k+1)) : X y ≤ W*S y := by
    have hs : Real.sqrt W ≤ W := by
      have h := Real.sqrt_le_sqrt (show W ≤ W^2 by nlinarith only [mul_le_mul_of_nonneg_right hW₁ hW₀.le])
      simpa only [Real.sqrt_sq hW₀.le] using h
    have hk : |y.val j| ≤ S y := Finset.single_le_sum (fun i _ ↦ abs_nonneg (y.val i)) (Finset.mem_univ j)
    change |Real.sqrt W*y.val j| ≤ _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs hk (abs_nonneg _) hW₀.le
  have hP (y : RingIncrements (k+1)) : (X y)^p ≤ K*Real.exp (S y) := by
    have hS := ringIncrementAbsSum_nonneg y
    have hp : 0 < (p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos p
    have hPow := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp (S y) hS p)
    have h := pow_le_pow_left₀ (abs_nonneg _) (hXS y) p
    rw [mul_pow] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq (by dsimp [K]; ring))
  have hSF (y : RingIncrements (k+1)) : Real.exp (S y) ≤ F y := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ W/8 by linarith) (ringIncrementAbsSum_nonneg y)
    simpa only [F,one_mul] using h
  have hFull : Integrable (fun y ↦ (X y)^p) P := by
    apply (hFI.const_mul K).mono' (hXm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact (hP y).trans (mul_le_mul_of_nonneg_left (hSF y) hK)
  refine ⟨hFull,?_⟩
  have hTail (y : RingIncrements (k+1)) (hy : y ∈ T) :
      (X y)^p ≤ (K*Real.exp (-(W^3/16)))*F y := by
    have hS : W^2 < S y := by
      have h := (show W^3 < X y from hy).trans_le (hXS y)
      apply (mul_lt_mul_iff_of_pos_left hW₀).mp
      rw [← pow_succ' W 2]
      exact h
    refine (hP y).trans ?_
    change K*Real.exp (S y) ≤ (K*Real.exp (-(W^3/16)))*Real.exp ((W/8)*S y)
    rw [mul_assoc K,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hK
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ W/16 by linarith) (ringIncrementAbsSum_nonneg y)
    have h₂ := mul_le_mul_of_nonneg_left hS.le (show 0 ≤ W/16 by positivity)
    change S y ≤ -(W^3/16)+(W/8)*S y
    nlinarith only [h₁,h₂]
  let C := K*Real.exp (-(W^3/16))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hTailL : (∫ y in T, (X y)^p ∂P) ≤ C*(∫ y, F y ∂P) := by
    calc
      _ ≤ ∫ y in T, C*F y ∂P :=
        setIntegral_mono_on hFull.integrableOn ((hFI.const_mul _).integrableOn) hT hTail
      _ ≤ ∫ y, C*F y ∂P :=
        setIntegral_le_integral (hFI.const_mul _) (ae_of_all _ fun y ↦ mul_nonneg hC (Real.exp_nonneg _))
      _ = _ := integral_const_mul _ _
  exact (hTailL.trans (mul_le_mul_of_nonneg_left hFint hC)).trans_eq (by
    unfold C K
    rw [mul_assoc ((p.factorial:ℝ)*W^p),← Real.exp_add]
    congr 2
    ring)

end NHBandPoisson
