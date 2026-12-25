module

public import NHBandPoisson.CrossoverCenterWishartMovingTube
public import NHBandPoisson.CrossoverCenterWishartMomentLimit
public import NHBandPoisson.CrossoverWeightedProbabilityTransfer

/-! The determinant tilt has asymptotically unit mass and preserves
the shrinking Wishart tube by a bounded second moment. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

def crossoverCenterWishartFieldDetPower {J : Type*} [Fintype J] {k : ℕ} (p : ℕ)
    (R : J→Matrix (Fin k) (Fin k) ℂ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal ((R i).det.re^p)

theorem measurable_crossoverCenterWishartFieldDetPower {J : Type*} [Fintype J] {k : ℕ} (p : ℕ) :
    Measurable (crossoverCenterWishartFieldDetPower (J:=J) (k:=k) p) :=
  Finset.measurable_prod _ fun i _ ↦
    (((Complex.continuous_re.comp continuous_id.matrix_det).pow p).measurable.ennreal_ofReal).comp
      (measurable_pi_apply i)

theorem lintegral_crossoverCenterWishartFieldDetPower_ne_top
    {J : Type*} [Fintype J] {k W : ℕ} (hW : 0<W) (hk : k≤W) (p : ℕ) :
    (∫⁻ R, crossoverCenterWishartFieldDetPower p R
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≠⊤ := by
  let ν := ginibreScaledWishartLaw (W:ℝ) W k
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  have hM : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ ENNReal.ofReal (A.det.re^p)) :=
    ((Complex.continuous_re.comp continuous_id.matrix_det).pow p).measurable.ennreal_ofReal
  unfold crossoverCenterWishartFieldDetPower
  rw [lintegral_pi_product_of_measurable ν (fun _ : J ↦ fun A : Matrix (Fin k) (Fin k) ℂ ↦
    ENNReal.ofReal (A.det.re^p)) (fun _ ↦ hM)]
  apply ENNReal.prod_ne_top
  intro i _
  have h₁ := lintegral_ginibreScaledWishartLaw_center_det_pow (W-k) k p (by simpa only [Nat.sub_add_cancel hk] using hW)
  simp only [Nat.sub_add_cancel hk] at h₁
  rw [show ν=ginibreScaledWishartLaw (W:ℝ) W k from rfl,h₁]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun _ _ ↦
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _)

def crossoverCenterWishartRadialTilt (k l W : ℕ) :
    Measure (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :=
  let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let d := crossoverCenterWishartFieldDetPower (J:=Fin (l+1)) (k:=k+1) (k+1)
  let a := ∫⁻ R,d R ∂μ
  if 0<a ∧ a<⊤ then a⁻¹ • μ.withDensity d else μ

theorem isProbabilityMeasure_crossoverCenterWishartRadialTilt (k l W : ℕ) :
    IsProbabilityMeasure (crossoverCenterWishartRadialTilt k l W) := by
  let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let d := crossoverCenterWishartFieldDetPower (J:=Fin (l+1)) (k:=k+1) (k+1)
  let a := ∫⁻ R,d R ∂μ
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  change IsProbabilityMeasure (if 0<a ∧ a<⊤ then a⁻¹ • μ.withDensity d else μ)
  split_ifs with ha
  · refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel ha.1.ne' ha.2.ne
  · infer_instance

set_option maxHeartbeats 5200000 in
theorem exists_tendsto_crossoverCenterWishartRadialTilt_tube
    (k : ℕ) (l W : ℕ→ℕ) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let μ n := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let d n := crossoverCenterWishartFieldDetPower (J:=Fin (l n+1)) (k:=k+1) (k+1)
    let a n := ∫⁻ R,d n R ∂μ n
    Tendsto a atTop (𝓝 1) ∧
      ∃ s : ℕ→ℝ,(∀ n,0≤s n) ∧ Tendsto s atTop (𝓝 0) ∧
        Tendsto (fun n ↦ crossoverCenterWishartRadialTilt k (l n) (W n)
          (ginibreScalarWishartTube (k:=k) (l:=l n) (s n))ᶜ) atTop (𝓝 0) := by
  intro μ d a
  let b n := W n-(k+1)
  let L n := l n+1
  have hWnat : Tendsto W atTop atTop := tendsto_atTop.2 fun m ↦ by
    filter_upwards [hWidth.eventually_ge_atTop (m:ℝ)] with n hn
    exact_mod_cast hn
  have hb : Tendsto b atTop atTop := tendsto_atTop.2 fun m ↦ by
    filter_upwards [hWnat.eventually_ge_atTop (m+(k+1))] with n hn
    unfold b
    omega
  have hk : ∀ᶠ n in atTop,k+1≤W n := hWnat.eventually_ge_atTop _
  have hAspect : Tendsto (fun n ↦ (L n:ℝ)/((b n+(k+1):ℕ):ℝ)) atTop (𝓝 τ) := by
    refine hTime.congr' ?_
    filter_upwards [hk] with n hn
    simp only [L,b,Nat.sub_add_cancel hn,Nat.cast_succ]
  have hMom (p : ℕ) :
      Tendsto (fun n ↦ (∫⁻ R,crossoverCenterWishartFieldDetPower p R ∂μ n).toReal) atTop
        (𝓝 (Real.exp (τ*crossoverCenterWishartMomentDerivative (k+1) p))) := by
    refine (tendsto_toReal_lintegral_crossoverCenterWishartDeterminantProduct (k+1) p b L hb hAspect).congr' ?_
    filter_upwards [hk] with n hn
    change (∫⁻ R, crossoverCenterWishartFieldDetPower p R
      ∂Measure.pi (fun _ : Fin (L n) ↦ ginibreScaledWishartLaw ((b n+(k+1):ℕ):ℝ) (b n+(k+1)) (k+1))).toReal=_
    simp only [b,L,Nat.sub_add_cancel hn,μ]
  have hMass : Tendsto a atTop (𝓝 1) := by
    have h := hMom (k+1)
    rw [crossoverCenterWishartMomentDerivative_rank,mul_zero,Real.exp_zero] at h
    have h' : Tendsto (fun n ↦ ENNReal.ofReal (a n).toReal) atTop (𝓝 (ENNReal.ofReal 1)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    rw [ENNReal.ofReal_one] at h'
    refine h'.congr' ?_
    filter_upwards [hk] with n hn
    exact ENNReal.ofReal_toReal (lintegral_crossoverCenterWishartFieldDetPower_ne_top (hW n) hn _)
  refine ⟨hMass,?_⟩
  let B₀ := max 0 (τ+1)
  obtain ⟨s,hs₀,hs,hTube⟩ := exists_tendsto_measure_crossoverCenterWishartMovingTube_compl k l W hW hWidth
    (le_max_left _ _) ((hTime.eventually_le_const (by linarith : τ<τ+1)).mono fun n hn ↦
      hn.trans (le_max_right _ _))
  refine ⟨s,hs₀,hs,?_⟩
  let A n := (ginibreScalarWishartTube (k:=k) (l:=l n) (s n))ᶜ
  have hA (n : ℕ) : MeasurableSet (A n) := (measurableSet_ginibreScalarWishartTube (s n)).compl
  let m₂ := Real.exp (τ*crossoverCenterWishartMomentDerivative (k+1) (2*(k+1)))
  have hMom₂ := (hMom (2*(k+1))).eventually_le_const (show m₂<m₂+1 by linarith)
  have hSq (n : ℕ) (R : Fin (l n+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
      (d n R)^2≤crossoverCenterWishartFieldDetPower (2*(k+1)) R := by
    unfold d crossoverCenterWishartFieldDetPower
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro i _
    rw [Nat.mul_comm 2 (k+1),pow_mul]
    by_cases h : 0≤(R i).det.re^(k+1)
    · rw [← ENNReal.ofReal_pow h]
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),zero_pow (by decide : 2≠0)]
      exact zero_le
  have hSecond : ∀ᶠ n in atTop,(∫⁻ R,(d n R)^2 ∂μ n)≤ENNReal.ofReal (m₂+1) := by
    filter_upwards [hMom₂,hk] with n hn hkn
    refine (lintegral_mono (hSq n)).trans ?_
    rw [← ENNReal.ofReal_toReal (lintegral_crossoverCenterWishartFieldDetPower_ne_top (hW n) hkn _)]
    exact ENNReal.ofReal_le_ofReal hn
  have hA₀ := hMass.eventually_const_lt (by norm_num : (1/2:ℝ≥0∞)<1)
  have hInv : ∀ᶠ n in atTop,(a n)⁻¹≤(1/2:ℝ≥0∞)⁻¹ :=
    hA₀.mono fun n hn ↦ ENNReal.inv_le_inv.mpr hn.le
  have h := tendsto_scaled_withDensity_apply_zero μ d
    (fun _ ↦ measurable_crossoverCenterWishartFieldDetPower _) A hA
    (fun n ↦ (a n)⁻¹) ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) hSecond hInv hTube
  refine h.congr' ?_
  filter_upwards [hA₀,hMass.eventually_lt_const (by simp : (1:ℝ≥0∞)<⊤)] with n hn hFin
  have ha : 0<a n := (by norm_num : (0:ℝ≥0∞)≤1/2).trans_lt hn
  change (a n)⁻¹*((μ n).withDensity (d n)) (A n)=_
  rw [crossoverCenterWishartRadialTilt,ite_eq_left ⟨ha,hFin⟩,Measure.smul_apply,smul_eq_mul]

end NHBandPoisson
