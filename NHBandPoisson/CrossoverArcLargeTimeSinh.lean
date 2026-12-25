module

public import NHBandPoisson.CrossoverArcHalfPeriodTail
public import NHBandPoisson.CrossoverArcShortArcSinh

/-! Below half the circle, the complete hyperbolic-sine majorant is
asymptotically attained, uniformly in the nonnegative source intensity. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology NNReal

namespace NHBandPoisson

def crossoverArcSinhMoment (T d y : ℝ) : ℝ :=
  d*Real.exp (d*y)*crossoverArcNormalizedSinh (d*Real.sqrt (T*y))

theorem crossoverArcSinhMoment_pos {T d y : ℝ} (hd : 0<d) :
    0<crossoverArcSinhMoment T d y := by
  let z := d*Real.sqrt (T*y)
  have hS : 0<crossoverArcNormalizedSinh z := by
    by_cases hz : z=0
    · rw [hz,crossoverArcNormalizedSinh_zero]; exact zero_lt_one
    · have hpos : 0<z := lt_of_le_of_ne (mul_nonneg hd.le (Real.sqrt_nonneg _)) (Ne.symm hz)
      rw [crossoverArcNormalizedSinh_eq hz]
      exact div_pos (by rw [Real.sinh_eq]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)) hpos
  exact mul_pos (mul_pos hd (Real.exp_pos _)) hS

private theorem shortArc_series_comparison {K : ℝ→ℝ} (hK : Continuous K) (hK₀ : ∀ x,0≤K x)
    (hP : Function.Periodic K 1) (hM : (∫ x in (0:ℝ)..1,K x)=1)
    {d T y H : ℝ} (hd : 0<d) (hd₁ : d≤1) (hT : 0≤T) (hy : 0≤y) (hH : 0≤H)
    (hTail : ∀ x∈Icc (3/2-d) (3/2+d),K x≤H) :
    let M := crossoverArcShortArcSecondMoment K T d y
    let B := crossoverArcSinhMoment T d y
    0≤1-M/B ∧ 1-M/B≤d*H := by
  intro M B
  let x := T*y
  let z := d*Real.sqrt x
  let a := crossoverArcShortArcCoefficient K d
  let b (m : ℕ) := d^(2*m+1)/((2*m+1).factorial:ℝ)
  have hx : 0≤x := mul_nonneg hT hy
  have hZ : z^2=x*d^2 := by dsimp [z]; rw [mul_pow,Real.sq_sqrt hx,mul_comm]
  have hB := crossoverArcSinhMoment_pos (T:=T) (y:=y) hd
  have hc (m : ℕ) : (1-d*H)*b m≤a m := by
    cases m with
    | zero =>
      change (1-d*H)*(d^(2*0+1)/((2*0+1).factorial:ℝ))≤d
      norm_num
      nlinarith [mul_nonneg (mul_nonneg hd.le hH) hd.le]
    | succ m =>
      have h := (crossoverArcHeatSimplexCoefficient_bounds m hK hK₀ hP hM hd.le hd₁ hH hTail).2.1
      simpa only [a,b,crossoverArcShortArcCoefficient,show 2*(m+1)+1=2*m+3 by omega] using h
  have hbk (m : ℕ) : x^m*b m=d*(z^(2*m)/((2*m+1).factorial:ℝ)) := by
    dsimp [b]
    rw [pow_mul z,hZ,pow_add d (2*m) 1,pow_one,mul_pow x (d^2),← pow_mul d]
    ring
  have haB := crossoverArcShortArcCoefficient_bounds hK hK₀ hP hM hd.le hd₁
  have hSA : Summable (fun m ↦ x^m*a m) :=
    (crossoverArc_shortArcSeries_le_exp hd.le hx (fun m ↦ (haB m).1) (fun m ↦ (haB m).2)).1
  have hSB : Summable (fun m ↦ x^m*b m) := by
    apply (crossoverArc_shortArcSeries_le_exp hd.le hx (fun m ↦ show 0≤b m by dsimp [b]; positivity)
      (fun _ ↦ le_rfl)).1
  have hLower := ((hSB.mul_left (1-d*H)).tsum_le_tsum (fun m ↦
    show (1-d*H)*(x^m*b m)≤x^m*a m by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hc m) (pow_nonneg hx m)) hSA)
  rw [tsum_mul_left] at hLower
  have hSumB : (∑' m,x^m*b m)=d*crossoverArcNormalizedSinh z := by simp_rw [hbk,tsum_mul_left,crossoverArcNormalizedSinh]
  rw [hSumB] at hLower
  have hLow : (1-d*H)*B≤M := by
    have h := mul_le_mul_of_nonneg_left hLower (Real.exp_nonneg (d*y))
    change (1-d*H)*(d*Real.exp (d*y)*crossoverArcNormalizedSinh z)≤Real.exp (d*y)*(∑' m,x^m*a m)
    linarith only [h]
  have hUp := (div_le_iff₀ hd).mp (crossoverArcShortArcSecondMoment_div_le_sinh hK hK₀ hP hM hd hd₁ hT hy)
  have hMd : M≤B := by
    change M≤d*Real.exp (d*y)*crossoverArcNormalizedSinh z
    simpa only [M,z,x,mul_assoc,mul_left_comm,mul_comm] using hUp
  exact ⟨sub_nonneg.mpr ((div_le_one hB).mpr hMd),by linarith only [(le_div_iff₀ hB).mpr hLow]⟩

theorem exists_crossoverArcShortArcSecondMoment_largeTime_relative {d₀ : ℝ} (hd₀ : 0≤d₀) (hd : d₀<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ {T d y : ℝ}, 2≤T → 0<d → d≤d₀ → 0≤y →
      let M := crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue (Real.toNNReal T⁻¹)) T d y
      let B := crossoverArcSinhMoment T d y
      0≤1-M/B ∧ 1-M/B≤d*C*Real.sqrt T*Real.exp (-((1/2-d₀)^2/4)*T) := by
  obtain ⟨C,hC,H⟩ := exists_crossoverArcCircleHeatValue_halfPeriod_tail hd₀ hd
  refine ⟨C,hC,?_⟩
  intro T d y hT hdpos hdd hy M B
  have ht : 0<Real.toNNReal T⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr (by linarith))
  obtain ⟨ha,hb⟩ := shortArc_series_comparison (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _)
    (integral_crossoverArcCircleHeatValue ht) hdpos (by linarith) (by linarith : 0≤T) hy
    (by positivity : 0≤C*Real.sqrt T*Real.exp (-((1/2-d₀)^2/4)*T))
    (fun x hx ↦ H hT x ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  exact ⟨ha,hb.trans_eq (by ring)⟩

theorem eventually_crossoverArcShortArcSecondMoment_largeTime {d₀ ε : ℝ} (hd₀ : 0≤d₀)
    (hd : d₀<1/2) (hε : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {d y : ℝ}, 0<d → d≤d₀ → 0≤y →
      |crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue (Real.toNNReal T⁻¹)) T d y /
        crossoverArcSinhMoment T d y-1|<ε := by
  obtain ⟨C,hC,H⟩ := exists_crossoverArcShortArcSecondMoment_largeTime_relative hd₀ hd
  let b := (1/2-d₀)^2/4
  have hb : 0<b := by apply div_pos (sq_pos_of_pos (sub_pos.mpr hd)) (by norm_num)
  have hDecay : Tendsto (fun T : ℝ ↦ d₀*C*(Real.sqrt T*Real.exp (-b*T))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) b hb).const_mul (d₀*C)
  filter_upwards [eventually_ge_atTop (2:ℝ),hDecay.eventually_lt_const hε] with T ht hsmall
  intro d y hdp hdd hy
  obtain ⟨hLo,hHi⟩ := H ht hdp hdd hy
  rw [abs_sub_comm,abs_of_nonneg hLo]
  refine hHi.trans_lt (lt_of_le_of_lt ?_ hsmall)
  dsimp only [b] at hsmall ⊢
  rw [← mul_assoc (d₀*C)]
  gcongr

end NHBandPoisson
