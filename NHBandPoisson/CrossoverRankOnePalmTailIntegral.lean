module

public import NHBandPoisson.CrossoverRankOnePalmDriftLocalization
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! On the event that bridge excursions stay below their linear
barrier, the normalized Palm mass has an exponential spatial tail. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem integral_crossoverIntervalExponential_tail_le {a b w : ℝ} (ha : 0<a) :
    (∫ x in Icc b (w-b), Real.exp (-a*min x (w-x))) ≤
      2*Real.exp (-a*b)/a := by
  let L (x : ℝ) := Real.exp (-a*x)
  let R (x : ℝ) := Real.exp (-a*(w-x))
  let E := Icc b (w-b)
  have hL : Continuous L := by unfold L; fun_prop
  have hR : Continuous R := by unfold R; fun_prop
  have hIntL : IntegrableOn L E := hL.continuousOn.integrableOn_compact isCompact_Icc
  have hIntR : IntegrableOn R E := hR.continuousOn.integrableOn_compact isCompact_Icc
  have hInt : IntegrableOn (fun x : ℝ ↦ Real.exp (-a*min x (w-x))) E := by
    exact (by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-a*min x (w-x)))).continuousOn.integrableOn_compact isCompact_Icc
  have hLeft : (∫ x in E, L x) ≤ Real.exp (-a*b)/a := by
    have hSub : E ⊆ Ici b := fun _ hx ↦ hx.1
    have h := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) b)
    have h' : IntegrableOn L (Ici b) := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (setIntegral_mono_set h' (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hSub.eventuallyLE).trans_eq ?_
    rw [integral_Ici_eq_integral_Ioi]
    unfold L
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
    ring
  have hRight : (∫ x in E, R x) ≤ Real.exp (-a*b)/a := by
    have hSub : E ⊆ Iic (w-b) := fun _ hx ↦ hx.2
    have he (x : ℝ) : R x = Real.exp (-a*w)*Real.exp (a*x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [R]
      ring
    have h' : IntegrableOn R (Iic (w-b)) := by
      rw [show R = _ from funext he]
      exact (integrableOn_exp_mul_Iic ha (w-b)).const_mul (Real.exp (-a*w))
    refine (setIntegral_mono_set h' (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hSub.eventuallyLE).trans_eq ?_
    simp_rw [he]
    rw [integral_const_mul,integral_exp_mul_Iic ha,← mul_div_assoc,← Real.exp_add]
    congr 2
    ring
  calc
    _ ≤ ∫ x in E, L x+R x := by
      refine setIntegral_mono_on hInt (hIntL.add hIntR) measurableSet_Icc fun x _ ↦ ?_
      rcases le_total x (w-x) with h|h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ = (∫ x in E, L x)+(∫ x in E, R x) := integral_add hIntL hIntR
    _ ≤ _ := (add_le_add hLeft hRight).trans_eq (by ring)

theorem integral_crossoverCircularExponential_tail_le {a b : ℝ} (ha : 0<a) :
    (∫ x in Icc b (1-b), Real.exp (-a*min x (1-x))) ≤
      2*Real.exp (-a*b)/a :=
  integral_crossoverIntervalExponential_tail_le ha

theorem crossoverRankOnePalm_tail_on_good_path (f : ℝ→ℝ) (hf : Continuous f)
    {T b s h : ℝ} (hT : 1≤T) (hb : 0≤b) (hs₀ : 1/4≤s) (hs₁ : s≤3/4)
    (hUpper : ∀ x ∈ Icc b (1-b), f x≤(T/8)*min x (1-x))
    (hLower : ∀ x ∈ Icc 0 T⁻¹, -h≤f x) :
    let G (x : ℝ) := Real.exp (f x-T*unitIntervalBridgeCovarianceKernel x s)
    (∫ x in Icc b (1-b), G x)/(∫ x in Icc 0 1, G x) ≤
      16*Real.exp (1+h-(T/8)*b) := by
  intro G
  have hT₀ : 0<T := by linarith
  have hG : Continuous G := by
    unfold G unitIntervalBridgeCovarianceKernel
    fun_prop
  have hG' : ∀ x, 0≤G x := fun _ ↦ Real.exp_nonneg _
  have hN : (∫ x in Icc b (1-b), G x) ≤ 2*Real.exp (-(T/8)*b)/(T/8) := by
    refine (setIntegral_mono_on
      (hG.continuousOn.integrableOn_compact isCompact_Icc)
      ((by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-(T/8)*min x (1-x)))).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc ?_).trans (integral_crossoverCircularExponential_tail_le (by positivity))
    intro x hx
    apply Real.exp_le_exp.mpr
    have hD := crossover_PalmDrift_drop_of_middle_mark hT₀.le
      (hb.trans hx.1) (hx.2.trans (by linarith)) hs₀ hs₁
    change f x-T*unitIntervalBridgeCovarianceKernel x s ≤ _
    linarith [hUpper x hx]
  have hInv : T⁻¹≤1 := inv_le_one_of_one_le₀ hT
  have hSub : Icc (0:ℝ) T⁻¹ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hInv
  have hDen : T⁻¹*Real.exp (-h-1) ≤ ∫ x in Icc (0:ℝ) 1, G x := by
    have h1 : (∫ _ in Icc (0:ℝ) T⁻¹, Real.exp (-h-1))=T⁻¹*Real.exp (-h-1) := by
      rw [setIntegral_const,measureReal_def,Real.volume_Icc,sub_zero,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hT₀.le),smul_eq_mul]
    rw [← h1]
    refine (setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
      (hG.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_).trans
      (setIntegral_mono_set (hG.continuousOn.integrableOn_compact isCompact_Icc)
        (ae_of_all _ hG') hSub.eventuallyLE)
    intro x hx
    apply Real.exp_le_exp.mpr
    have hD := crossover_PalmDrift_lower_near_mark hT₀.le hx.1 (by linarith : 0≤s)
    have hTx : T*x≤1 := by
      have hh := mul_le_mul_of_nonneg_left hx.2 hT₀.le
      rwa [mul_inv_cancel₀ hT₀.ne'] at hh
    change -h-1≤f x-T*unitIntervalBridgeCovarianceKernel x s
    linarith [hLower x hx]
  have hPos : 0<T⁻¹*Real.exp (-h-1) := mul_pos (inv_pos.mpr hT₀) (Real.exp_pos _)
  have hN₀ : 0≤2*Real.exp (-(T/8)*b)/(T/8) := by positivity
  calc
    _ ≤ (2*Real.exp (-(T/8)*b)/(T/8))/(T⁻¹*Real.exp (-h-1)) :=
      div_le_div₀ hN₀ hN hPos hDen
    _ = _ := by
      symm
      rw [show 1+h-(T/8)*b = -(T/8)*b - (-h-1) by ring,Real.exp_sub]
      field_simp [hT₀.ne',Real.exp_ne_zero]
      <;> ring

end NHBandPoisson
