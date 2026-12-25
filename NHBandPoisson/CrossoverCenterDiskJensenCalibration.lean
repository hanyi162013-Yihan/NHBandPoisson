module

public import NHBandPoisson.CrossoverPalmMassAsymptotics
public import NHBandPoisson.CrossoverDiskTranslationAverage

/-! The stationary count projection and the reduced Palm Jensen bound
force the large-disk center multiplier to be one. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossover_palmMass_of_diskCountLimit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℝ→E) (Z Y : E) (p : ℝ→ℝ) {a : ℝ} (ha : 0<a)
    (hLimit : Tendsto (fun R : ℝ ↦ (Real.pi*R^2)⁻¹ • K R) atTop (𝓝 Y))
    (hInner : inner ℝ Z Y=‖Y‖^2) (b : ℝ)
    (hCampbell : ∀ᶠ R : ℝ in atTop,
      inner ℝ Z (K (R-b))-a ≤ a*p R ∧ a*p R ≤ inner ℝ Z (K (R+b))-a) :
    Tendsto (fun R : ℝ ↦ p R/R^2) atTop (𝓝 (Real.pi*‖Y‖^2/a)) := by
  let C := Real.pi*‖Y‖^2/a
  have hInv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hBracket (u : ℝ) :
      Tendsto (fun R : ℝ ↦ (inner ℝ Z (K (R+u))-a)/a/R^2) atTop (𝓝 C) := by
    have hMoved := tendsto_crossover_shiftedDiskCount_of_limit K Y hLimit u
    have h := (innerSL ℝ Z).continuous.continuousAt.tendsto.comp hMoved
    simp only [innerSL_apply_apply,hInner] at h
    have hScaled := (h.const_mul (Real.pi/a)).sub (hInv.pow 2)
    simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hScaled
    have hC : Real.pi/a*‖Y‖^2=C := by unfold C; ring
    rw [hC] at hScaled
    refine hScaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    simp only [Function.comp_apply,innerSL_apply_apply,real_inner_smul_right]
    field_simp [Real.pi_pos.ne',ha.ne',hR.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hBracket (-b)) (hBracket b) ?_ ?_
  · filter_upwards [hCampbell] with R hR
    have h : (inner ℝ Z (K (R-b))-a)/a≤p R := by
      apply (div_le_iff₀ ha).mpr
      simpa only [mul_comm] using hR.1
    simpa only [sub_eq_add_neg] using div_le_div_of_nonneg_right h (sq_nonneg R)
  · filter_upwards [hCampbell] with R hR
    have h : p R≤(inner ℝ Z (K (R+b))-a)/a := by
      apply (le_div_iff₀ ha).mpr
      simpa only [mul_comm] using hR.2
    exact div_le_div_of_nonneg_right h (sq_nonneg R)

set_option maxHeartbeats 3200000 in
theorem crossover_centerDiskProjection_eq_constant_of_palmJensen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℝ→E) (Z Y e : E) (he : ‖e‖=1) (hMean : inner ℝ e Y=Real.pi⁻¹)
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] (hAtom : μ {0}=0)
    (hInt : ∀ R>0,Integrable (logarithmicDiskWeight R) μ)
    (A B D b : ℝ)
    (hBound : ∀ r>0,r≤1 → μ.real (ball (0:ℂ) r)≤A*r^2)
    (hLimit : Tendsto (fun R : ℝ ↦ (Real.pi*R^2)⁻¹ • K R) atTop (𝓝 Y))
    (hInner : inner ℝ Z Y=‖Y‖^2)
    (hCampbell : ∀ᶠ R : ℝ in atTop,
      inner ℝ Z (K (R-b))-Real.pi⁻¹ ≤ Real.pi⁻¹ * μ.real (ball (0:ℂ) R) ∧
      Real.pi⁻¹ * μ.real (ball (0:ℂ) R) ≤ inner ℝ Z (K (R+b))-Real.pi⁻¹)
    (hJensen : ∀ᶠ R : ℝ in atTop, 2*(∫ z,logarithmicDiskWeight R z ∂μ)≤R^2+B*R+D) :
    Y=Real.pi⁻¹ • e ∧ Tendsto (fun R : ℝ ↦ μ.real (ball (0:ℂ) R)/R^2) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ 2*(∫ z,logarithmicDiskWeight R z ∂μ)/R^2) atTop (𝓝 1) := by
  let a := Real.pi⁻¹
  let c := Real.pi*‖Y‖^2/a
  have ha : 0<a := inv_pos.mpr Real.pi_pos
  have hPalm : Tendsto (fun R : ℝ ↦ μ.real (ball (0:ℂ) R)/R^2) atTop (𝓝 c) :=
    tendsto_crossover_palmMass_of_diskCountLimit K Z Y _ ha hLimit hInner b hCampbell
  obtain ⟨M,_,hM⟩ := exists_crossover_palmDiskMass_bound_of_local_and_limit μ A c hBound hPalm
  have hLog := tendsto_crossover_logarithmicDiskWeight_of_diskMassLimit μ hAtom hInt M c hM hPalm
  have hInv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₁ : Tendsto (fun _ : ℝ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hError : Tendsto (fun R : ℝ ↦ 1+B*R⁻¹+D*(R⁻¹)^2) atTop (𝓝 1) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using
      (h₁.add (hInv.const_mul B)).add ((hInv.pow 2).const_mul D)
  have hc : c≤1 := by
    apply le_of_tendsto_of_tendsto hLog hError
    filter_upwards [hJensen,eventually_gt_atTop (0:ℝ)] with R hR hPos
    refine (div_le_div_of_nonneg_right hR (sq_nonneg R)).trans_eq ?_
    field_simp [hPos.ne']
  have hNormSq : ‖Y‖^2≤a^2 := by
    have hJ := (div_le_iff₀ ha).mp hc
    have h' : ‖Y‖^2≤a/Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).mpr
      simpa only [mul_one,mul_comm] using hJ
    exact h'.trans_eq (by unfold a; rw [div_eq_mul_inv,pow_two])
  have hNorm : ‖Y‖≤a := (sq_le_sq₀ (norm_nonneg Y) ha.le).mp hNormSq
  have he' : ‖a • e‖=a := by rw [norm_smul,Real.norm_of_nonneg ha.le,he,mul_one]
  have hY : Y=a • e := by
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜:=ℝ) (hNorm.trans_eq he'.symm)
    change inner ℝ Y (a • e)=‖a • e‖^2
    rw [real_inner_smul_right,real_inner_comm e Y,hMean,he']
    exact (pow_two a).symm
  have hcOne : c=1 := by
    unfold c
    rw [hY,he']
    unfold a
    field_simp [Real.pi_pos.ne']
  rw [hcOne] at hPalm hLog
  exact ⟨hY,hPalm,hLog⟩

end NHBandPoisson
