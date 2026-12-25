module

public import NHBandPoisson.OriginExpectedDiskCount
public import NHBandPoisson.PeriodicMeanDensityRotation
public import NHBandPoisson.RingDensityLocalVariation

/-! The disk primitive in the v64 density proof determines an annular
average, which controls the point density by the local variation bound. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

/-- Expected fraction of ring eigenvalues with squared modulus below `q`. -/
def ringSpectralDiskFraction (W L : ℕ) (q : ℝ) : ℝ :=
  (expectedSpectrum (matrixLaw W L)).real (ball (0:ℂ) (Real.sqrt q))/((W*L:ℕ):ℝ)

theorem ringSpectralDiskFraction_eq_integral {W L : ℕ} (hW : 0<W) (hL : 0<L) (q : ℝ) :
    ringSpectralDiskFraction W L q=∫ w in ball (0:ℂ) (Real.sqrt q),(finiteRingDensity W L w).toReal := by
  rw [ringSpectralDiskFraction,expectedSpectrum_real_ball_eq_finiteRingDensity hW hL]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.mul_pos hW hL).ne')

theorem abs_annulus_differenceQuotient_sub_one_le
    (F χ : ℝ → ℝ) {x s W A B e : ℝ} (hx : 0≤x) (hs : 0<s) (hW : 0<W)
    (hA : 0≤A) (he : 0≤e)
    (hExp : ∀ q ∈ ({x^2,(x+s)^2}:Set ℝ),
      |F q-(q+χ q/W)|≤A*(q*e+W⁻¹^5))
    (hχ : |χ ((x+s)^2)-χ (x^2)|≤B*((x+s)^2-x^2)) :
    |(F ((x+s)^2)-F (x^2))/((x+s)^2-x^2)-1| ≤
      B/W+A*((1+x/s)*e+2*W⁻¹^5/s^2) := by
  let a := x^2
  let b := (x+s)^2
  let Δ := b-a
  have hΔEq : Δ=s*(2*x+s) := by unfold Δ a b; ring
  have hΔ : 0<Δ := by rw [hΔEq]; positivity
  have hΔs : s^2≤Δ := by rw [hΔEq]; nlinarith [mul_nonneg hx hs.le]
  let E (q : ℝ) := F q-(q+χ q/W)
  have hEa : |E a|≤A*(a*e+W⁻¹^5) := hExp a (Or.inl rfl)
  have hEb : |E b|≤A*(b*e+W⁻¹^5) := hExp b (Or.inr rfl)
  have hEq : (F b-F a)/Δ-1=(χ b-χ a)/W/Δ+(E b-E a)/Δ := by
    have hΔ' : b-a≠0 := hΔ.ne'
    unfold E Δ
    field_simp [hW.ne',hΔ']
    ring
  have hSum : (b+a)/Δ≤1+x/s := by
    have hAux : 2*a≤(x/s)*Δ := by
      rw [hΔEq,div_mul_eq_mul_div, mul_comm s (2*x+s), ← mul_assoc,
        mul_div_cancel_right₀ _ hs.ne']
      unfold a
      nlinarith [mul_nonneg hx hs.le]
    apply (div_le_iff₀ hΔ).mpr
    change b+a≤(1+x/s)*(b-a)
    rw [add_mul,one_mul]
    dsimp only [Δ] at hAux
    linarith
  change |(F b-F a)/Δ-1|≤_
  rw [hEq]
  calc
    _ ≤ |(χ b-χ a)/W/Δ|+|(E b-E a)/Δ| := abs_add_le _ _
    _ ≤ B/W + ((A*(b*e+W⁻¹^5))+(A*(a*e+W⁻¹^5)))/Δ := by
      rw [abs_div,abs_div,abs_div,abs_of_pos hW,abs_of_pos hΔ]
      apply add_le_add
      · apply (div_le_iff₀ hΔ).mpr
        have hB : |χ b-χ a|≤B*Δ := hχ
        calc
          _ ≤ B*Δ/W := div_le_div_of_nonneg_right hB hW.le
          _ = B/W*Δ := by ring
      · exact div_le_div_of_nonneg_right
          ((abs_sub_le (E b) (0:ℝ) (E a)).trans
            (by simpa only [sub_zero,zero_sub,abs_neg] using add_le_add hEb hEa)) hΔ.le
    _ = B/W+A*((b+a)/Δ*e+2*W⁻¹^5/Δ) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hSum he)
        (div_le_div_of_nonneg_left (by positivity : 0≤2*W⁻¹^5) (sq_pos_of_pos hs) hΔs)) hA) _

theorem abs_pi_mul_density_sub_one_le_of_diskFraction
    (d : ℂ→ℝ) (hd : Continuous d) (hRadial : ∀ z w : ℂ, ‖z‖=‖w‖ → d z=d w)
    {x s e v : ℝ} (hx : 0≤x) (hs : 0<s)
    (hVar : ∀ t∈Icc x (x+s), |d (t:ℂ)-d (x:ℂ)|≤v)
    (hAverage : |((∫ w in ball (0:ℂ) (x+s),d w)-(∫ w in ball (0:ℂ) x,d w))/
        ((x+s)^2-x^2)-1|≤e) :
    |Real.pi*d (x:ℂ)-1|≤e+Real.pi*v := by
  let S := ball (0:ℂ) x
  let T := ball (0:ℂ) (x+s)
  let U := T\S
  let Δ := (x+s)^2-x^2
  have hΔ : 0<Δ := by unfold Δ; nlinarith [mul_nonneg hx hs.le,sq_pos_of_pos hs]
  have hST : S⊆T := ball_subset_ball (by linarith)
  have hFin : volume T≠⊤ := measure_ball_lt_top.ne
  have hU : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
  have hFinU : volume U<⊤ := (measure_mono sdiff_subset).trans_lt hFin.lt_top
  have hVolBall (r : ℝ) (hr : 0≤r) : (volume : Measure ℂ).real (ball 0 r)=Real.pi*r^2 := by
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have hVol : (volume : Measure ℂ).real U=Real.pi*Δ := by
    unfold U
    rw [measureReal_sdiff hST measurableSet_ball hFin,hVolBall _ (by positivity),hVolBall _ hx]
    unfold Δ
    ring
  have hInt : IntegrableOn d T :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hJU : IntegrableOn d U := hInt.mono_set sdiff_subset
  have hConst : IntegrableOn (fun _ : ℂ ↦ d (x:ℂ)) U := integrableOn_const hFinU.ne
  have hPoint (w : ℂ) (hw : w∈U) : ‖d w-d (x:ℂ)‖≤v := by
    change w∈T ∧ w∉S at hw
    have ht : ‖w‖∈Icc x (x+s) := by
      have hL := hw.2
      have hR := hw.1
      rw [mem_ball,dist_zero_right,not_lt] at hL
      rw [mem_ball,dist_zero_right] at hR
      exact ⟨hL,hR.le⟩
    have hEq := hRadial w ((‖w‖:ℝ):ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)])
    rw [Real.norm_eq_abs,hEq]
    exact hVar ‖w‖ ht
  have hNear : |(∫ w in U,d w)-Real.pi*Δ*d (x:ℂ)|≤v*(Real.pi*Δ) := by
    have h := norm_setIntegral_le_of_norm_le_const hFinU hPoint
    rw [integral_sub hJU hConst,setIntegral_const,smul_eq_mul,hVol,Real.norm_eq_abs] at h
    exact h
  have hAve : |(∫ w in U,d w)/Δ-1|≤e := by
    rw [setIntegral_sdiff measurableSet_ball hInt hST]
    exact hAverage
  have hNear' : |Real.pi*d (x:ℂ)-(∫ w in U,d w)/Δ|≤Real.pi*v := by
    have hEq : (∫ w in U,d w)/Δ-Real.pi*d (x:ℂ)=((∫ w in U,d w)-Real.pi*Δ*d (x:ℂ))/Δ := by
      field_simp [hΔ.ne']
    rw [abs_sub_comm,hEq,abs_div,abs_of_pos hΔ]
    apply (div_le_iff₀ hΔ).mpr
    exact hNear.trans_eq (by ring)
  exact (abs_sub_le _ _ _).trans (by linarith)

end NHBandPoisson
