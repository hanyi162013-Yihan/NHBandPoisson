module

public import NHBandPoisson.CrossoverCenterPalmCampbell
public import NHBandPoisson.CrossoverCompactDensityTests
public import NHBandPoisson.CrossoverLogarithmicDiskIntegral
public import Mathlib.MeasureTheory.Group.Prod

/-! A logarithmic pair test averaged over pins in a unit disk.
Local-uniform density convergence suffices for this unbounded test. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def crossoverCenterPalmLogTest (R : ℝ) (x : Fin 2→ℂ) : ℝ :=
  ((closedBall (0:ℂ) 1).indicator (fun _ ↦ (1:ℝ)) (x 0))*
    (2*logarithmicDiskWeight R (x 1-x 0))

theorem measurable_crossoverCenterPalmLogTest (R : ℝ) : Measurable (crossoverCenterPalmLogTest R) := by
  unfold crossoverCenterPalmLogTest
  exact ((measurable_const.indicator measurableSet_closedBall).comp (measurable_pi_apply 0)).mul
    (measurable_const.mul ((measurable_logarithmicDiskWeight R).comp ((measurable_pi_apply 1).sub (measurable_pi_apply 0))))

theorem crossoverCenterPalmLogTest_nonneg (R : ℝ) (x : Fin 2→ℂ) : 0≤crossoverCenterPalmLogTest R x := by
  unfold crossoverCenterPalmLogTest
  apply mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (mul_nonneg (by norm_num) _)
  exact logarithmicDiskWeight_nonneg R (x 1-x 0)

private theorem crossoverCenterPalmLogTest_eq_zero_outside {R : ℝ} (hR : 0<R) (x : Fin 2→ℂ)
    (hx : x∉closedBall 0 (1+R)) : crossoverCenterPalmLogTest R x=0 := by
  by_cases h₀ : x 0∈closedBall (0:ℂ) 1
  · have hFar : ¬‖x 1-x 0‖≤R := by
      intro hd
      apply hx
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
      have h₀' : ‖x 0‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using h₀
      intro i
      fin_cases i
      · simpa using h₀'.trans (le_add_of_nonneg_right hR.le)
      · have h := (norm_le_norm_sub_add (x 1) (x 0)).trans (add_le_add hd h₀')
        simpa only [Fin.reduceFinMk,add_comm R] using h
    simp [crossoverCenterPalmLogTest,logarithmicDiskWeight,hFar]
  · simp [crossoverCenterPalmLogTest,h₀]

private theorem integrable_crossoverCenterPalmLogTest {R : ℝ} (hR : 0<R) :
    Integrable (crossoverCenterPalmLogTest R) := by
  let B := closedBall (0:ℂ) 1
  let f := B.indicator (fun _ : ℂ ↦ (1:ℝ))
  let g (z : ℂ) := 2*logarithmicDiskWeight R z
  have hOne : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) B volume :=
    integrableOn_const (isCompact_closedBall (0:ℂ) 1).measure_lt_top.ne
  have hf : Integrable f := hOne.integrable_indicator measurableSet_closedBall
  have hg : Integrable g := (integrable_logarithmicDiskWeight hR).const_mul 2
  have hProd := hf.mul_prod hg
  have hSub := (measurePreserving_prod_sub (volume:Measure ℂ) volume).integrable_comp_of_integrable hProd
  have hTwo := (volume_preserving_finTwoArrow ℂ).integrable_comp_of_integrable hSub
  exact hTwo

theorem integral_crossoverCenterPalmLogTest_mul_factorialDensity {τ R : ℝ} (hτ : 0<τ) (_hR : 0<R) :
    (∫ x,crossoverCenterPalmLogTest R x*crossoverCenterCanonicalFactorialDensity 1 hτ x) =
      2*(∫ z,logarithmicDiskWeight R z*crossoverCenterReducedPalmDensity hτ z) := by
  let B := closedBall (0:ℂ) 1
  let f := B.indicator (fun _ : ℂ ↦ (1:ℝ))
  let g (z : ℂ) := 2*(logarithmicDiskWeight R z*crossoverCenterReducedPalmDensity hτ z)
  let H (p : ℂ × ℂ) := f p.1*g p.2
  have hSub := (measurePreserving_prod_sub (volume:Measure ℂ) volume).integral_comp'
    (f:=MeasurableEquiv.shearSubRight ℂ) H
  have hTwo := (measurePreserving_finTwoArrow (volume:Measure ℂ)).integral_comp'
    (fun p : ℂ × ℂ ↦ H (p.1,p.2-p.1))
  change (∫ p : ℂ × ℂ,H (p.1,p.2-p.1) ∂(volume:Measure ℂ).prod volume)=_ at hSub
  rw [← hTwo] at hSub
  change (∫ x : Fin 2→ℂ,H (x 0,x 1-x 0) ∂(volume:Measure (Fin 2→ℂ)))=_ at hSub
  have hEq (x : Fin 2→ℂ) :
      crossoverCenterPalmLogTest R x*crossoverCenterCanonicalFactorialDensity 1 hτ x =
        Real.pi⁻¹*H (x 0,x 1-x 0) := by
    have he : (![x 0,x 1] : Fin 2→ℂ)=x := by funext i; fin_cases i <;> simp
    have h := crossoverCenterCanonicalFactorialDensity_pair_difference hτ (x 0) (x 1)
    rw [he] at h
    unfold crossoverCenterPalmLogTest H f g B
    rw [h]
    ring
  simp_rw [hEq]
  rw [integral_const_mul]
  change Real.pi⁻¹*(∫ x : Fin 2→ℂ,H (x 0,x 1-x 0))=_
  rw [hSub]
  unfold H
  rw [integral_prod_mul]
  change Real.pi⁻¹*((∫ x : ℂ,B.indicator (1:ℂ→ℝ) x)*(∫ z,g z))=_
  rw [integral_indicator_one (show MeasurableSet B from measurableSet_closedBall)]
  change Real.pi⁻¹*(volume.real B*(∫ z,g z))=_
  have hVol : (volume:Measure ℂ).real B=Real.pi := by
    simp [B,Measure.real,Complex.volume_closedBall]
  rw [hVol,← mul_assoc,inv_mul_cancel₀ Real.pi_pos.ne',one_mul]
  exact integral_const_mul _ _

theorem tendsto_lintegral_crossoverPalmLogTest_of_factorialShape
    {τ R : ℝ} (hτ : 0<τ) (hR : 0<R)
    (M : ℕ→Measure (Fin 2→ℂ)) (F : ℕ→(Fin 2→ℂ)→ℝ) (θ : ℝ)
    (hF₀ : ∀ᶠ n in atTop,∀ x,0≤F n x) (hF : ∀ᶠ n in atTop,Measurable (F n))
    (hLim : TendstoLocallyUniformly F (fun x ↦ θ*crossoverCenterCanonicalFactorialDensity 1 hτ x) atTop)
    (hCoarea : ∀ᶠ n in atTop,∀ (g : (Fin 2→ℂ)→ℝ≥0∞),Measurable g →
      (∀ x∉closedBall 0 (1+R),g x=0) →
      (∫⁻ x,g x ∂M n)=∫⁻ x,g x*ENNReal.ofReal (F n x)) :
    Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal (crossoverCenterPalmLogTest R x) ∂M n) atTop
      (𝓝 (ENNReal.ofReal (θ*(2*(∫ z,logarithmicDiskWeight R z*crossoverCenterReducedPalmDensity hτ z))))) := by
  let T := crossoverCenterPalmLogTest R
  have h := tendsto_lintegral_of_compact_test_of_density (μ:=volume)
    (isCompact_closedBall (0:Fin 2→ℂ) (1+R))
    (measurable_crossoverCenterPalmLogTest R) (integrable_crossoverCenterPalmLogTest hR)
    (crossoverCenterPalmLogTest_nonneg R) (crossoverCenterPalmLogTest_eq_zero_outside hR)
    M F _ hF₀ hF (continuous_const.mul (continuous_crossoverCenterCanonicalFactorialDensity 1 hτ))
    hLim (hCoarea.mono fun n hn ↦ hn (fun x ↦ ENNReal.ofReal (T x))
      (measurable_crossoverCenterPalmLogTest R).ennreal_ofReal
      (fun x hx ↦ by
        change ENNReal.ofReal (crossoverCenterPalmLogTest R x)=0
        rw [crossoverCenterPalmLogTest_eq_zero_outside hR x hx,ENNReal.ofReal_zero]))
  have hEq (x : Fin 2→ℂ) : T x*(θ*crossoverCenterCanonicalFactorialDensity 1 hτ x)=
      θ*(T x*crossoverCenterCanonicalFactorialDensity 1 hτ x) := by ring
  have hI : (∫ x,T x*(θ*crossoverCenterCanonicalFactorialDensity 1 hτ x)) =
      θ*(2*(∫ z,logarithmicDiskWeight R z*crossoverCenterReducedPalmDensity hτ z)) := by
    simp_rw [hEq]
    rw [integral_const_mul]
    exact congrArg (θ * ·) (integral_crossoverCenterPalmLogTest_mul_factorialDensity hτ hR)
  change Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal (T x) ∂M n) atTop
    (𝓝 (ENNReal.ofReal (∫ x,T x*(θ*crossoverCenterCanonicalFactorialDensity 1 hτ x)))) at h
  rwa [hI] at h

set_option maxHeartbeats 6000000 in
theorem tendsto_lintegral_crossoverCenterPalmLogTest
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ R : ℝ} (hτ : 0<τ) (hR : 0<R)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal (crossoverCenterPalmLogTest R x)
      ∂crossoverCenterMicroscopicFactorialIntensity 1 (l n) (1+k n)) atTop
      (𝓝 (ENNReal.ofReal (2*(∫ z,logarithmicDiskWeight R z*crossoverCenterReducedPalmDensity hτ z)))) := by
  let W n := 1+k n
  let p n := W n-2
  let F n := crossoverCenterFiniteFactorialDensity 1 (l n) (p n)
  let M n := crossoverCenterMicroscopicFactorialIntensity 1 (l n) (W n)
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hk
  have hP : Tendsto p atTop atTop := tendsto_atTop.2 fun b ↦
    (hW.eventually_ge_atTop (b+2)).mono (fun n hn ↦ by unfold p; omega)
  have hLim := tendstoLocallyUniformly_crossoverCenterFiniteFactorialDensity 1 l W hl hW hτ hRatio
  have hMₙ : ∀ᶠ n in atTop,Measurable (F n) := by
    filter_upwards [hl.eventually_ge_atTop 2,hP.eventually_ge_atTop (schurFlagRegularityMinWidth 2)] with n hn hp
    exact (continuous_crossoverCenterFiniteFactorialDensity 1 _ _ (by omega) (hp.trans (Nat.le_add_left _ _))).measurable
  have hC : ∀ᶠ n in atTop,∀ (g : (Fin 2→ℂ)→ℝ≥0∞),Measurable g →
      (∀ x∉closedBall 0 (1+R),g x=0) →
      (∫⁻ x,g x ∂M n)=∫⁻ x,g x*ENNReal.ofReal (F n x) := by
    filter_upwards [hMₙ,hW.eventually_ge_atTop 2] with n hn hw g hg _
    have hN : 2+p n=W n := Nat.add_sub_of_le hw
    have hD := crossoverCenterMicroscopicFactorialIntensity_eq_withDensity 1 (l n) (p n)
    change crossoverCenterMicroscopicFactorialIntensity 1 (l n) (2+p n)=
      (volume:Measure (Fin 2→ℂ)).withDensity (fun x ↦ ENNReal.ofReal (F n x)) at hD
    rw [hN] at hD
    change (∫⁻ x,g x ∂crossoverCenterMicroscopicFactorialIntensity 1 (l n) (W n))=_
    rw [hD,lintegral_withDensity_eq_lintegral_mul _ hn.ennreal_ofReal hg]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have h := tendsto_lintegral_crossoverPalmLogTest_of_factorialShape hτ hR M F 1
    (.of_forall fun n x ↦ crossoverCenterFiniteFactorialDensity_nonneg 1 (l n) (p n) x) hMₙ
    (by simpa only [one_mul] using hLim) hC
  simpa only [M,one_mul] using h

end NHBandPoisson
