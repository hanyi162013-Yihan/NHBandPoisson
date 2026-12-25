module

public import NHBandPoisson.GinibreMicroscopicUnfoldedUnits
public import NHBandPoisson.CrossoverCenterWindowConfigurationLimit

/-! The ordinary factorial density and the normalized divided density
use the same finite Schur flag formula at a moving bulk center. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def crossoverBulkFiniteFactorialDensity (l k j : ℕ) (a : ℂ) (x : Fin j→ℂ) : ℝ :=
  ringGinibreSchurDensity (1+k) (l+1) j a x

def crossoverBulkFiniteDividedDensity (l k j : ℕ) (a : ℂ) (x : Fin j→ℂ) : ℝ :=
  ginibreOrbitalCorrelationConstant j*ringGinibreSchurDividedDensity (1+k) (l+1) j a x

theorem crossoverBulkFiniteDividedDensity_eq_calibrated
    (l k j : ℕ) (a : ℂ) (x : Fin j→ℂ) (hj : j≤1+k) :
    let d := schurFlagRingLayout (ringGinibreSchurSizeEq (W:=1+k) (L:=l+1) (by omega) (by omega))
      (ringGinibreSchurComplementSizeEq (by omega) (by omega) hj)
    let q := schurFlagRingPivots d hj
    crossoverBulkFiniteDividedDensity l k j a x =
      (schurFlagFiniteDividedDensity d q
        (fun i ↦ crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) ((1+k:ℕ):ℝ) a (x i))).toReal /
        ginibreMicroscopicDividedScale j ((1+k)*(l+1)) := by
  intro d q
  let c := ginibreOrbitalCorrelationConstant j
  let D := (schurFlagFiniteDividedDensity d q
    (fun i ↦ crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) ((1+k:ℕ):ℝ) a (x i))).toReal /
      ginibreMicroscopicDividedScale j ((1+k)*(l+1))
  have h : ringGinibreSchurDividedDensity (1+k) (l+1) j a x=D/c :=
    ringGinibreSchurDividedDensity_eq_calibrated (W:=1+k) (L:=l+1) (by omega) (by omega) hj a x
  change c*ringGinibreSchurDividedDensity (1+k) (l+1) j a x=D
  rw [h]
  calc
    c*(D/c)=(D/c)*c := mul_comm _ _
    _=D := div_mul_cancel₀ D (ginibreOrbitalCorrelationConstant_pos j).ne'

theorem crossoverBulkFiniteFactorialDensity_eq_weight_mul_divided
    (l k j : ℕ) (a : ℂ) (x : Fin j→ℂ) :
    crossoverBulkFiniteFactorialDensity l k j a x =
      (squaredVandermonde x/ginibreOrbitalCorrelationConstant j)*crossoverBulkFiniteDividedDensity l k j a x := by
  unfold crossoverBulkFiniteFactorialDensity ringGinibreSchurDensity crossoverBulkFiniteDividedDensity
  have h := (ginibreOrbitalCorrelationConstant_pos j).ne'
  field_simp

theorem crossoverBulkFiniteFactorialDensity_nonneg (l k j : ℕ) (a : ℂ) (x : Fin j→ℂ) :
    0≤crossoverBulkFiniteFactorialDensity l k j a x := by
  by_cases h : j≤1+k
  · exact (ringGinibreSchurDensity_is_factorialDensity (by omega) (by omega) h a).2.1 x
  · unfold crossoverBulkFiniteFactorialDensity ringGinibreSchurDensity ringGinibreSchurDividedDensity
    simp [h]

theorem measurable_crossoverBulkFiniteFactorialDensity (l k j : ℕ) (a : ℂ) :
    Measurable (crossoverBulkFiniteFactorialDensity l k j a) := by
  by_cases h : j≤1+k
  · exact (ringGinibreSchurDensity_is_factorialDensity (by omega) (by omega) h a).1
  · have he (x : Fin j→ℂ) : crossoverBulkFiniteFactorialDensity l k j a x=0 := by
      unfold crossoverBulkFiniteFactorialDensity ringGinibreSchurDensity ringGinibreSchurDividedDensity
      simp [h]
    rw [show crossoverBulkFiniteFactorialDensity l k j a=(fun _ ↦ 0) from funext he]
    exact measurable_const

theorem bandSpectralFactorialIntensity_eq_withDensity_crossoverBulk
    (l k j : ℕ) (a : ℂ) (hj : j≤1+k) :
    bandSpectralFactorialIntensity (matrixLaw (1+k) (l+1)) j (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) a =
      volume.withDensity (fun x ↦ ENNReal.ofReal (crossoverBulkFiniteFactorialDensity l k j a x)) := by
  have hS : ginibreUnfoldingScale (1+k) (l+1)=Real.sqrt ((l+1:ℝ)*(1+k:ℕ)) := by
    unfold ginibreUnfoldingScale
    push_cast
    rw [mul_comm]
  exact hS ▸ (ringGinibreSchurDensity_is_factorialDensity (by omega) (by omega) hj a).2.2

theorem lintegral_crossoverBulkFiniteFactorialDensity (l k j : ℕ) (a : ℂ) (hj : j≤1+k)
    (g : (Fin j→ℂ)→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x,g x ∂bandSpectralFactorialIntensity (matrixLaw (1+k) (l+1)) j
      (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) a)=
      ∫⁻ x,g x*ENNReal.ofReal (crossoverBulkFiniteFactorialDensity l k j a x) := by
  rw [bandSpectralFactorialIntensity_eq_withDensity_crossoverBulk l k j a hj,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_crossoverBulkFiniteFactorialDensity l k j a).ennreal_ofReal hg]
  exact lintegral_congr fun x ↦ mul_comm _ _

theorem tendstoLocallyUniformly_crossoverBulkFiniteFactorialDensity_of_divided
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (a : ℕ→ℂ) (j : ℕ) (θ : ℝ)
    (h : TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (k n) (j+1) (a n))
      (fun x ↦ θ*(crossoverCenterCanonicalLimit j hτ x).re) atTop) :
    TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteFactorialDensity (l n) (k n) (j+1) (a n))
      (fun x ↦ θ*crossoverCenterCanonicalFactorialDensity j hτ x) atTop := by
  let v (x : Fin (j+1)→ℂ) := squaredVandermonde x/ginibreOrbitalCorrelationConstant (j+1)
  have hv : TendstoLocallyUniformly (fun _ : ℕ ↦ v) v atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε x
    exact ⟨univ,univ_mem,.of_forall fun n y hy ↦ by simp [hε]⟩
  have hV := hv.mul₀ h ((continuous_squaredVandermonde _).div_const _)
    (continuous_const.mul (continuous_crossoverCenterCanonicalLimit_re j hτ))
  apply (hV.congr fun n x ↦ (crossoverBulkFiniteFactorialDensity_eq_weight_mul_divided _ _ _ _ _).symm).congr_right
  intro x
  change v x*(θ*(crossoverCenterCanonicalLimit j hτ x).re)=_
  unfold v crossoverCenterCanonicalFactorialDensity crossoverCenterFactorialDensity
    squaredVandermonde ginibreOrbitalCorrelationConstant
  ring

end NHBandPoisson
