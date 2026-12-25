module

public import NHBandPoisson.GinibreAngularMixedCubicBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Sixth moments of the two filter values and of their difference
give a second-moment bound for the cubic replacement error. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

theorem eLpNorm_norm_add_norm_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1≤p) {f g : Ω → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ ‖f x‖+‖g x‖) p μ≤eLpNorm f p μ+eLpNorm g p μ := by
  have h := eLpNorm_add_le (f:=fun x ↦ ‖f x‖) (g:=fun x ↦ ‖g x‖) (μ:=μ) hp
  change eLpNorm (fun x ↦ ‖f x‖+‖g x‖) p μ ≤ _ at h
  simpa only [eLpNorm_norm _ hf,eLpNorm_norm _ hg] using h

private theorem holderTriple_ofReal_of_inv_add {a b c : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a⁻¹+b⁻¹=c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos ha,← ENNReal.ofReal_inv_of_pos hb,← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_add (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le),h]

private theorem eLpNorm_mul_three_two_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    eLpNorm (f*g*h) 2 μ≤eLpNorm f 6 μ*eLpNorm g 6 μ*eLpNorm h 6 μ := by
  let : ENNReal.HolderTriple 6 6 3 := by
    simpa using holderTriple_ofReal_of_inv_add (a:=6) (b:=6) (c:=3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let : ENNReal.HolderTriple 3 6 2 := by
    simpa using holderTriple_ofReal_of_inv_add (a:=3) (b:=6) (c:=2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfg := eLpNorm_smul_le_mul_eLpNorm (p:=6) (q:=6) (r:=3) hf hg
  have hfn := eLpNorm_smul_le_mul_eLpNorm (p:=3) (q:=6) (r:=2) (hf.mul hg) hh
  change eLpNorm (f*g) 3 μ≤_ at hfg
  change eLpNorm (f*g*h) 2 μ≤_ at hfn
  exact hfn.trans (mul_le_mul' hfg le_rfl)

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem aestronglyMeasurable_ginibreAngularMixedCubic_re {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → M} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    AEStronglyMeasurable (fun x ↦ (ginibreAngularMixedCubic (X x) (Y x)).re) μ := by
  have hT : Continuous (fun A : M ↦ A.trace.re) := Complex.continuous_re.comp continuous_id.matrix_trace
  exact hT.comp_aestronglyMeasurable
    ((hX.mul (hY.pow 2)).sub ((hX.pow 2).mul hY))

theorem eLpNorm_ginibreAngularMixedCubic_difference_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y U V : Ω → M} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
    {R D : Ω → ℝ} (hR : AEStronglyMeasurable R μ) (hD : AEStronglyMeasurable D μ)
    (hr : ∀ x, ‖X x‖≤R x ∧ ‖Y x‖≤R x ∧ ‖U x‖≤R x ∧ ‖V x‖≤R x)
    (hd : ∀ x, ‖X x-U x‖≤D x ∧ ‖Y x-V x‖≤D x) :
    eLpNorm (fun x ↦ (ginibreAngularMixedCubic (X x) (Y x)).re-
      (ginibreAngularMixedCubic (U x) (V x)).re) 2 μ≤
        ENNReal.ofReal (6*(k:ℝ))*(eLpNorm R 6 μ)^2*eLpNorm D 6 μ := by
  let F (x : Ω) := (ginibreAngularMixedCubic (X x) (Y x)).re-(ginibreAngularMixedCubic (U x) (V x)).re
  have hF : AEStronglyMeasurable F μ :=
    (aestronglyMeasurable_ginibreAngularMixedCubic_re hX hY).sub
      (aestronglyMeasurable_ginibreAngularMixedCubic_re hU hV)
  have hBound (x : Ω) : ‖F x‖≤6*(k:ℝ)*(R x)^2*D x := by
    change |(ginibreAngularMixedCubic (X x) (Y x)).re-(ginibreAngularMixedCubic (U x) (V x)).re|≤_
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (norm_ginibreAngularMixedCubic_sub_le _ _ _ _
      (hr x).1 (hr x).2.1 (hr x).2.2.1 (hr x).2.2.2 (hd x).1 (hd x).2)
  have hEq : (fun x ↦ 6*(k:ℝ)*(R x)^2*D x)=(6*(k:ℝ)) • (R*R*D) := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,pow_two]
    ring
  have hm := eLpNorm_mono_real (p:=2) hF hBound
  rw [hEq,eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (by positivity)] at hm
  exact hm.trans ((mul_le_mul' le_rfl (eLpNorm_mul_three_two_le hR hR hD)).trans_eq
    (by simp only [pow_two,mul_assoc]))

theorem eLpNorm_ginibreAngularMixedCubic_re_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → M} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    {R : Ω → ℝ} (hR : AEStronglyMeasurable R μ) (hr : ∀ x, ‖X x‖≤R x ∧ ‖Y x‖≤R x) :
    eLpNorm (fun x ↦ (ginibreAngularMixedCubic (X x) (Y x)).re) 2 μ≤
      ENNReal.ofReal (6*(k:ℝ))*(eLpNorm R 6 μ)^3 := by
  have hz : AEStronglyMeasurable (fun _ : Ω ↦ (0:M)) μ := aestronglyMeasurable_const
  have h := eLpNorm_ginibreAngularMixedCubic_difference_le hX hY hz hz hR hR
    (fun x ↦ ⟨(hr x).1,(hr x).2,by simpa only [norm_zero] using (norm_nonneg _).trans (hr x).1,
      by simpa only [norm_zero] using (norm_nonneg _).trans (hr x).1⟩)
    (fun x ↦ by simpa only [sub_zero] using hr x)
  simpa only [ginibreAngularMixedCubic,Matrix.zero_mul,Matrix.mul_zero,sub_self,Matrix.trace_zero,
    Complex.zero_re,sub_zero,pow_succ,← mul_assoc] using h

theorem eLpNorm_ginibreAngularMixedCubic_difference_of_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y U V : Ω → M} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
    {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hXn : eLpNorm X 6 μ ≤ ENNReal.ofReal B) (hYn : eLpNorm Y 6 μ ≤ ENNReal.ofReal B)
    (hUn : eLpNorm U 6 μ ≤ ENNReal.ofReal B) (hVn : eLpNorm V 6 μ ≤ ENNReal.ofReal B)
    (hXU : eLpNorm (X-U) 6 μ ≤ ENNReal.ofReal T) (hYV : eLpNorm (Y-V) 6 μ ≤ ENNReal.ofReal T) :
    eLpNorm (fun x ↦ (ginibreAngularMixedCubic (X x) (Y x)).re-
      (ginibreAngularMixedCubic (U x) (V x)).re) 2 μ ≤ ENNReal.ofReal (192*(k:ℝ)*B^2*T) := by
  let R (x : Ω) := (‖X x‖+‖Y x‖)+(‖U x‖+‖V x‖)
  let Z (x : Ω) := ‖X x-U x‖+‖Y x-V x‖
  have hR : AEStronglyMeasurable R μ := (hX.norm.add hY.norm).add (hU.norm.add hV.norm)
  have hZ : AEStronglyMeasurable Z μ := (hX.sub hU).norm.add (hY.sub hV).norm
  have hRn : eLpNorm R 6 μ ≤ ENNReal.ofReal (4*B) := by
    have h := eLpNorm_add_le (f:=fun x ↦ ‖X x‖+‖Y x‖) (g:=fun x ↦ ‖U x‖+‖V x‖)
      (μ:=μ) (by norm_num : (1:ℝ≥0∞) ≤ 6)
    refine h.trans ((add_le_add (eLpNorm_norm_add_norm_le (by norm_num) hX hY)
      (eLpNorm_norm_add_norm_le (by norm_num) hU hV)).trans ?_)
    refine (add_le_add (add_le_add hXn hYn) (add_le_add hUn hVn)).trans_eq ?_
    rw [← ENNReal.ofReal_add hB hB,← ENNReal.ofReal_add (add_nonneg hB hB) (add_nonneg hB hB)]
    congr 1
    ring
  have hZn : eLpNorm Z 6 μ ≤ ENNReal.ofReal (2*T) := by
    refine (eLpNorm_norm_add_norm_le (by norm_num) (hX.sub hU) (hY.sub hV)).trans
      ((add_le_add hXU hYV).trans_eq ?_)
    rw [← ENNReal.ofReal_add hT hT,two_mul]
  refine (eLpNorm_ginibreAngularMixedCubic_difference_le hX hY hU hV hR hZ ?_ ?_).trans ?_
  · intro x
    have hxn := norm_nonneg (X x)
    have hyn := norm_nonneg (Y x)
    have hun := norm_nonneg (U x)
    have hvn := norm_nonneg (V x)
    unfold R
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · exact fun _ ↦ ⟨le_add_of_nonneg_right (norm_nonneg _),le_add_of_nonneg_left (norm_nonneg _)⟩
  refine (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hRn 2)) hZn).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem ginibreMemLp_two_and_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {D : ℝ} (hD : 0≤D)
    (h : eLpNorm f 2 μ≤ENNReal.ofReal D) :
    MemLp f 2 μ ∧ (∫ x, (f x)^2 ∂μ)≤D^2 := by
  have hLp : MemLp f 2 μ := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hLp,?_⟩
  rw [← ofReal_lpNorm hLp] at h
  have hReal : lpNorm f 2 μ≤D := (ENNReal.ofReal_le_ofReal_iff hD).mp h
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf] at hReal
  have hTwo : (2:ℝ≥0∞).toReal=((2:ℕ):ℝ) := by norm_num
  rw [hTwo] at hReal
  simp only [Nat.cast_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] at hReal
  have hS : Real.sqrt (∫ x, (f x)^2 ∂μ)≤D := by simpa only [Real.sqrt_eq_rpow,one_div] using hReal
  exact (Real.sqrt_le_iff.mp hS).2

end NHBandPoisson
