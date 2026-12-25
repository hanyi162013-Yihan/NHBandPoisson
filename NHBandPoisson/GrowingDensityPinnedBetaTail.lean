module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The mass of the missing direction has a uniform exponential tail
after rescaling by the width, in either of the two pinned branches. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

/-- Unnormalized density on `(0,1)` after dividing out the partition at zero. -/
def growingDensityPinnedBetaWeight (a m : ℕ) (Z : ℝ → ℝ) (u : ℝ) : ℝ :=
  u^a * (1-u)^m * Z u

private theorem growingDensityPinnedBetaWeight_nonneg {a m : ℕ} {Z : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (hZ : 1 ≤ Z u) :
    0 ≤ growingDensityPinnedBetaWeight a m Z u := by
  unfold growingDensityPinnedBetaWeight
  exact mul_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg (sub_nonneg.mpr hu.2.le) _))
    (zero_le_one.trans hZ)

private theorem growingDensityPinnedBetaWeight_tilt_le {a m : ℕ} {Z : ℝ → ℝ} {w c u : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (hs : 0 < c*w/4)
    (hGap : c*w/2 ≤ (m:ℝ)-w*(1-c)) (hZ : Z u ≤ (1-u)^(-w*(1-c))) :
    Real.exp (c*w/4*u) * growingDensityPinnedBetaWeight a m Z u ≤
      u^a * Real.exp (-(c*w/4*u)) := by
  have hbase : 0 < 1-u := sub_pos.mpr hu.2
  have hLog : Real.log (1-u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos hbase]
  have hK : 0 ≤ (m:ℝ)-w*(1-c) := (by linarith : (0:ℝ) ≤ c*w/2).trans hGap
  have hPow : (1-u)^m * (1-u)^(-w*(1-c)) =
      Real.exp (((m:ℝ)-w*(1-c))*Real.log (1-u)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hbase, Real.rpow_def_of_pos hbase]
    ring_nf
  unfold growingDensityPinnedBetaWeight
  calc
    _ ≤ Real.exp (c*w/4*u) * (u^a * (1-u)^m * (1-u)^(-w*(1-c))) := by
      gcongr
      exact mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg hbase.le _)
    _ = u^a * Real.exp (c*w/4*u + ((m:ℝ)-w*(1-c))*Real.log (1-u)) := by
      rw [Real.exp_add, ← hPow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hu.1.le _)
      have hA := mul_le_mul_of_nonneg_left hLog hK
      have hB := mul_le_mul_of_nonneg_right hGap hu.1.le
      nlinarith only [hA,hB]

private theorem growingDensityPinnedBeta_gamma_integral (a : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u^a * Real.exp (-(s*u))) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), u^a * Real.exp (-(s*u))) = (1/s)^(a+1) * (a.factorial:ℝ) := by
  constructor
  · simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(a:ℝ)) (p:=1) (b:=s)
        (by exact neg_one_lt_zero.trans_le (Nat.cast_nonneg _) : (-1:ℝ) < (a:ℝ)) zero_lt_one hs
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(a:ℝ)+1) (r:=s)
      (by positivity) hs
    simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
    rw [show (a:ℝ)+1 = ((a+1:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast] at h
    exact h

theorem growingDensityPinnedBeta_exponentialMoment {a m : ℕ} {Z : ℝ → ℝ} {w c : ℝ}
    (hZm : Measurable Z) (hw : 1 ≤ w) (hc : 0 < c) (hm : (m:ℝ) ≤ w)
    (hGap : c*w/2 ≤ (m:ℝ)-w*(1-c))
    (hZ : ∀ u ∈ Ioo (0:ℝ) 1, 1 ≤ Z u ∧ Z u ≤ (1-u)^(-w*(1-c))) :
    let p := growingDensityPinnedBetaWeight a m Z
    let s := c*w/4
    let I := Ioo (0:ℝ) 1
    let B := 2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(8/c)^(a+1)
    IntegrableOn p I ∧ IntegrableOn (fun u ↦ Real.exp (s*u)*p u) I ∧
      0 < (∫ u in I, p u) ∧
      (∫ u in I, Real.exp (s*u) * p u) / (∫ u in I, p u) ≤ B := by
  dsimp only
  let p := growingDensityPinnedBetaWeight a m Z
  let s := c*w/4
  let I := Ioo (0:ℝ) 1
  let B := 2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(8/c)^(a+1)
  let g (u : ℝ) := u^a * Real.exp (-(s*u))
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hs : 0 < s := by dsimp only [s]; positivity
  have hp : Measurable p := by unfold p growingDensityPinnedBetaWeight; fun_prop
  have hI : I ⊆ Ioi (0:ℝ) := Ioo_subset_Ioi_self
  have hp₀ (u : ℝ) (hu : u ∈ I) : 0 ≤ p u :=
    growingDensityPinnedBetaWeight_nonneg hu (hZ u hu).1
  have hpg (u : ℝ) (hu : u ∈ I) : Real.exp (s*u)*p u ≤ g u :=
    growingDensityPinnedBetaWeight_tilt_le hu hs hGap (hZ u hu).2
  have hGamma := growingDensityPinnedBeta_gamma_integral a hs
  have hg : IntegrableOn g I := hGamma.1.mono_set hI
  have hpLe (u : ℝ) (hu : u ∈ I) : p u ≤ Real.exp (s*u)*p u := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hs.le hu.1.le)) (hp₀ u hu)
  have hpt : IntegrableOn (fun u ↦ Real.exp (s*u)*p u) I := by
    apply hg.mono' ((by fun_prop : Measurable (fun u ↦ Real.exp (s*u)*p u)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hp₀ u hu))]
    exact hpg u hu
  have hpi : IntegrableOn p I := by
    apply hg.mono' hp.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (hp₀ u hu)]
    exact (hpLe u hu).trans (hpg u hu)
  have hUpper : (∫ u in I, Real.exp (s*u)*p u) ≤ (1/s)^(a+1) * (a.factorial:ℝ) := by
    calc
      _ ≤ ∫ u in I, g u := integral_mono_ae hpt hg
        ((ae_restrict_mem measurableSet_Ioo).mono hpg)
      _ ≤ ∫ u in Ioi (0:ℝ), g u := setIntegral_mono_set hGamma.1
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ mul_nonneg (pow_nonneg hu.le _) (Real.exp_nonneg _))
        (Filter.Eventually.of_forall hI)
      _ = _ := hGamma.2
  let r := 1 / (2*w)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hrI : Ioo (0:ℝ) r ⊆ I := Ioo_subset_Ioo_right hr₁
  have hLocal (u : ℝ) (hu : u ∈ Ioo (0:ℝ) r) : (1/2:ℝ)*u^a ≤ p u := by
    have huI := hrI hu
    have hPow : (1/2:ℝ) ≤ (1-u)^m := by
      have hBern := one_add_mul_le_pow (a:=-u) (by linarith [huI.2]) m
      have hMul : (m:ℝ)*u ≤ (1/2:ℝ) := calc
        _ ≤ w*r := mul_le_mul hm hu.2.le hu.1.le hw₀.le
        _ = _ := by dsimp only [r]; field_simp
      simp only [← sub_eq_add_neg, mul_neg] at hBern
      linarith
    unfold p growingDensityPinnedBetaWeight
    calc
      _ ≤ u^a * (1-u)^m := by rw [mul_comm (1/2:ℝ)]; gcongr; exact pow_nonneg hu.1.le _
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg (sub_nonneg.mpr huI.2.le) _)) (hZ u huI).1
  have hLocalInt : IntegrableOn (fun u : ℝ ↦ (1/2:ℝ)*u^a) (Ioo 0 r) :=
    ((by fun_prop : Continuous (fun u : ℝ ↦ (1/2:ℝ)*u^a)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hLower : r^(a+1) / (2*((a+1:ℕ):ℝ)) ≤ (∫ u in I, p u) := by
    calc
      _ = ∫ u in Ioo (0:ℝ) r, (1/2:ℝ)*u^a := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr.le,
          intervalIntegral.integral_const_mul, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero a),sub_zero,Nat.cast_add,Nat.cast_one]
        have hA : (0:ℝ) < (a:ℝ)+1 := by positivity
        field_simp [hA.ne']
      _ ≤ ∫ u in Ioo (0:ℝ) r, p u := integral_mono_ae hLocalInt (hpi.mono_set hrI)
        ((ae_restrict_mem measurableSet_Ioo).mono hLocal)
      _ ≤ _ := setIntegral_mono_set hpi ((ae_restrict_mem measurableSet_Ioo).mono hp₀)
        (Filter.Eventually.of_forall hrI)
  have hPos : 0 < (∫ u in I, p u) := (by positivity : 0 < r^(a+1)/(2*((a+1:ℕ):ℝ))).trans_le hLower
  change IntegrableOn p I ∧ IntegrableOn (fun u ↦ Real.exp (s*u)*p u) I ∧
    0 < (∫ u in I, p u) ∧ (∫ u in I, Real.exp (s*u)*p u) / (∫ u in I, p u) ≤ B
  refine ⟨hpi,hpt,hPos, (div_le_iff₀ hPos).mpr (hUpper.trans ?_)⟩
  calc
    _ = B*(r^(a+1)/(2*((a+1:ℕ):ℝ))) := by
      have hScale : (8/c)*r = 1/s := by dsimp only [r,s]; field_simp; ring
      rw [← hScale, mul_pow]
      dsimp only [B]
      have hA : (0:ℝ) < ((a+1:ℕ):ℝ) := by positivity
      field_simp [hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (by dsimp only [B]; positivity)

/-- Integrating the logarithmic derivative bound for the tilted partition. -/
theorem growingDensityPinnedBeta_partitionRatio {Z d : ℝ → ℝ} {K : ℝ}
    (hZ : ContinuousOn Z (Ico (0:ℝ) 1))
    (hZpos : ∀ u ∈ Ico (0:ℝ) 1, 0 < Z u)
    (hD : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt (fun v ↦ Real.log (Z v)) (d u) u)
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ d u ∧ (1-u)*d u ≤ K) :
    ∀ u ∈ Ioo (0:ℝ) 1, 1 ≤ Z u/Z 0 ∧ Z u/Z 0 ≤ (1-u)^(-K) := by
  let I := Ico (0:ℝ) 1
  let f (u : ℝ) := Real.log (Z u)
  let g (u : ℝ) := f u + K*Real.log (1-u)
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl,zero_lt_one⟩
  have hf : ContinuousOn f I := by
    intro u hu
    exact (Real.continuousAt_log (hZpos u hu).ne').comp_continuousWithinAt (hZ u hu)
  have hg : ContinuousOn g I := by
    refine hf.add (continuousOn_const.mul ?_)
    intro u hu
    exact (Real.continuousAt_log (sub_pos.mpr hu.2).ne').comp_continuousWithinAt
      (continuous_const.sub continuous_id).continuousWithinAt
  have hgD (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (d u - K/(1-u)) u := by
    have hSub : HasDerivAt (fun v : ℝ ↦ 1-v) (-1) u := by
      exact (hasDerivAt_id u).const_sub 1
    have hLog := (Real.hasDerivAt_log (sub_pos.mpr hu.2).ne').comp u hSub
    simpa only [g, f, Function.comp_apply, mul_neg, mul_one, div_eq_mul_inv, sub_eq_add_neg] using
      (hD u hu).fun_add (hLog.const_mul K)
  have hMon : MonotoneOn f I := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) hf
    · intro u hu
      rw [show interior I = Ioo 0 1 from interior_Ico] at hu
      exact (hD u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [show interior I = Ioo 0 1 from interior_Ico] at hu
      rw [(hD u hu).deriv]
      exact (hd u hu).1
  have hAnti : AntitoneOn g I := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) hg
    · intro u hu
      rw [show interior I = Ioo 0 1 from interior_Ico] at hu
      exact (hgD u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [show interior I = Ioo 0 1 from interior_Ico] at hu
      rw [(hgD u hu).deriv, sub_nonpos, le_div_iff₀ (sub_pos.mpr hu.2), mul_comm]
      exact (hd u hu).2
  intro u hu
  have huI : u ∈ I := ⟨hu.1.le,hu.2⟩
  have hZu := hZpos u huI
  have hZ0 := hZpos 0 h0
  have hRg : 0 < Z u/Z 0 := div_pos hZu hZ0
  refine ⟨(le_div_iff₀ hZ0).mpr ?_, ?_⟩
  · simpa only [f, one_mul, Real.exp_log hZ0, Real.exp_log hZu] using
      Real.exp_le_exp.mpr (hMon h0 huI hu.1.le)
  · rw [Real.rpow_def_of_pos (sub_pos.mpr hu.2), ← Real.exp_log hRg]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hZu.ne' hZ0.ne']
    have hLe := hAnti h0 huI hu.1.le
    dsimp only [g, f] at hLe
    simp only [sub_zero,Real.log_one,mul_zero,add_zero] at hLe
    linarith

theorem growingDensityPinnedBeta_tail_fraction {a m : ℕ} {Z : ℝ → ℝ} {w c : ℝ}
    (hZm : Measurable Z) (hw : 1 ≤ w) (hc : 0 < c) (hm : (m:ℝ) ≤ w)
    (hGap : c*w/2 ≤ (m:ℝ)-w*(1-c))
    (hZ : ∀ u ∈ Ioo (0:ℝ) 1, 1 ≤ Z u ∧ Z u ≤ (1-u)^(-w*(1-c))) (x : ℝ) :
    let p := growingDensityPinnedBetaWeight a m Z
    let I := Ioo (0:ℝ) 1
    let B := 2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(8/c)^(a+1)
    (∫ u in I ∩ {u | x < w*u}, p u) / (∫ u in I, p u) ≤ B * Real.exp (-c*x/4) := by
  let p := growingDensityPinnedBetaWeight a m Z
  let I := Ioo (0:ℝ) 1
  let A := I ∩ {u | x < w*u}
  let s := c*w/4
  let C := Real.exp (-c*x/4)
  let B := 2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(8/c)^(a+1)
  obtain ⟨hp, hpE, hPos, hMom⟩ := growingDensityPinnedBeta_exponentialMoment (a:=a) hZm hw hc hm hGap hZ
  have hA : MeasurableSet A := measurableSet_Ioo.inter
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
  have hSub : A ⊆ I := inter_subset_left
  have hAe (u : ℝ) (hu : u ∈ A) : p u ≤ C * (Real.exp (s*u)*p u) := by
    have hp₀ := growingDensityPinnedBetaWeight_nonneg (a:=a) (m:=m) hu.1 (hZ u hu.1).1
    calc
      _ = 1 * p u := (one_mul _).symm
      _ ≤ (C*Real.exp (s*u))*p u := by
        apply mul_le_mul_of_nonneg_right _ hp₀
        dsimp [C,s]
        rw [← Real.exp_add]
        have hh := mul_le_mul_of_nonneg_left hu.2.le hc.le
        exact Real.one_le_exp (by linarith)
      _ = _ := mul_assoc _ _ _
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hCp : IntegrableOn (fun u ↦ C * (Real.exp (s*u)*p u)) I := hpE.const_mul C
  have hNum : (∫ u in A, p u) ≤ C*(∫ u in I, Real.exp (s*u)*p u) := by
    calc
      _ ≤ ∫ u in A, C * (Real.exp (s*u)*p u) := integral_mono_ae (hp.mono_set hSub)
        (hCp.mono_set hSub) ((ae_restrict_mem hA).mono hAe)
      _ ≤ ∫ u in I, C * (Real.exp (s*u)*p u) := setIntegral_mono_set hCp
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ mul_nonneg hC
          (mul_nonneg (Real.exp_nonneg _) (growingDensityPinnedBetaWeight_nonneg hu (hZ u hu).1)))
        (Filter.Eventually.of_forall hSub)
      _ = _ := integral_const_mul _ _
  change (∫ u in A, p u) / (∫ u in I, p u) ≤ B*C
  calc
    _ ≤ (C*(∫ u in I, Real.exp (s*u)*p u))/(∫ u in I, p u) :=
      div_le_div_of_nonneg_right hNum hPos.le
    _ ≤ B*C := by rw [mul_div_assoc, mul_comm B C]; exact mul_le_mul_of_nonneg_left hMom hC

end NHBandPoisson
