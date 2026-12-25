module

public import NHBandPoisson.CrossoverCenterRetainedOrdinaryMeasure
public import NHBandPoisson.CrossoverSpatialDividedPrefactorLimit
public import NHBandPoisson.CrossoverCompactTangentReturn
public import NHBandPoisson.CrossoverPositiveExactPartition
public import NHBandPoisson.CrossoverCenterPrefactorAssembly

/-! The exact heat change of measure cancels the width correction in
the finite centered divided prefactor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem toReal_crossoverCenterRetainedOrdinaryCoefficient (k l W : ℕ) (hWp : k+1<W) :
    let s := (l+1:ℝ)*(3/(2*(W:ℝ)))
    (crossoverCenterRetainedOrdinaryCoefficient k l W).toReal =
      (ginibreAngularGaussianVolume (k+1) l 0 (W:ℝ) /
        ginibreAngularGaussianVolume (k+1) l 0 ((W-(k+1):ℕ):ℝ)) *
        crossoverCompactTangentReturnFactor (k+1) s := by
  intro s
  let t := 3/(2*(W:ℝ))
  let D := crossoverCompactCyclicLinearJacobian (k+1) l 0 *
    (ginibreHeatGaussianPrefactor (k+1) t)^(l+1)
  have hW : 0<W := by omega
  have hp : 0<W-(k+1) := Nat.sub_pos_of_lt hWp
  have ht : 0<t := by unfold t; positivity
  have ht' : t=1/((W:ℝ)*(2*(1-(0:ℝ))/3)) := by
    unfold t
    field_simp
    ring
  have hs : 0<s := mul_pos (by positivity) ht
  have hD : 0<D := mul_pos (crossoverCompactCyclicLinearJacobian_pos le_rfl zero_lt_one)
    (pow_pos (ginibreHeatGaussianPrefactor_pos _ _ ht) _)
  have hG := ginibreHeatGaussianPrefactor_pos (k+1) s hs
  have hP := ginibreUnitarySpectralHeatPeak_pos (k+1) s hs
  have hDiv : 0 < ginibreAngularGaussianVolume (k+1) l 0 ((W-(k+1):ℕ):ℝ) := by
    have h := (crossoverCompactAngularTangentVolume_ne_zero_ne_top k l (W-(k+1)) hp).1
    rw [crossoverCompactAngularTangentVolume_eq_ofReal_gaussianVolume k l _ hp] at h
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)
  change (ginibreSpectralHeatKernel (k+1) s 1 * ENNReal.ofReal D⁻¹ *
    (crossoverCompactAngularTangentVolume k l (W-(k+1)))⁻¹).toReal = _
  rw [ginibreSpectralHeatKernel_one _ hs,crossoverCompactAngularTangentVolume_eq_ofReal_gaussianVolume _ _ _ hp,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hP.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le),ENNReal.toReal_ofReal hDiv.le,
    ginibreAngularGaussianVolume_eq_heatPrefactors _ _ le_rfl zero_lt_one (Nat.cast_pos.mpr hW) ht',
    crossoverCompactTangentReturnFactor_eq_heatRatio _ hs]
  change _ = (ginibreHeatGaussianPrefactor (k+1) s/D)/_ * _
  field_simp [hD.ne', hG.ne', hDiv.ne']

theorem crossoverSpatialCenteredDividedPrefactor_mul_centerRetainedOrdinaryCoefficient
    (k l p : ℕ) (hp : 0<p) :
    let W := (k+1)+p
    let N := W*(l+1)
    let s := (l+1:ℝ)*(3/(2*(W:ℝ)))
    (crossoverSpatialCenteredDividedPrefactor k l p / ginibreMicroscopicDividedScale (k+1) N) *
      (crossoverCenterRetainedOrdinaryCoefficient k l W).toReal =
      (ginibreFrameTrueTangentMeasure k l W 0 univ).toReal * crossoverCompactTangentReturnFactor (k+1) s := by
  intro W N s
  have hp' : k+1<W := by unfold W; omega
  have hSub : W-(k+1)=p := by unfold W; omega
  rw [toReal_crossoverCenterRetainedOrdinaryCoefficient k l W hp']
  rw [hSub,← mul_assoc,crossoverSpatialCenteredDividedPrefactor_div_scale_mul_angularVolumeRatio k l p hp]

set_option maxHeartbeats 8500000 in
theorem tendsto_crossoverSpatialCenteredDividedPrefactor_mul_retainedCoefficient
    (k : ℕ) (l W : ℕ→ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto W atTop atTop) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let d := k+1
    let N n := W n*(l n+1)
    let p n := W n-d
    let e := Real.exp (-τ*(d:ℝ)^3/2)
    let u := Real.exp (τ*((-14*(d:ℝ)^3+7*(d:ℝ))/48+(d:ℝ)^3/2))
    Tendsto (fun n ↦
      (((crossoverSpatialCenteredDividedPrefactor k (l n) (p n) / ginibreMicroscopicDividedScale d (N n)) *
        (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal:ℝ):ℂ) * (e:ℂ) * (u:ℂ))
      atTop (𝓝 (crossoverCompactPrefactor d τ (ginibreFlatCompactVolumeConstant d))) := by
  intro d N p e u
  let s n := (l n+1:ℝ)*(3/(2*(W n:ℝ)))
  let T := crossoverBrownianTime τ
  have hT : 0<T := by unfold T crossoverBrownianTime; positivity
  have hs : Tendsto s atTop (𝓝 T) := by
    have h := hRatio.const_mul (3/2:ℝ)
    have hT' : (3/2:ℝ)*τ=T := by unfold T crossoverBrownianTime; ring
    rw [hT'] at h
    refine h.congr fun n ↦ ?_
    change (3/2:ℝ)*((l n+1:ℝ)/(W n:ℝ))=s n
    unfold s
    ring
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hWidth
  let c := Real.exp (τ*crossoverPositivePressure k 0)
  have hP₀ := tendsto_ginibreFrameTrueTangentMeasure_univ_eq_pressure k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl (by norm_num) zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l W hL hW hWide hτ hRatio
  have hP : Tendsto (fun n ↦ (ginibreFrameTrueTangentMeasure k (l n) (W n) 0 univ).toReal)
      atTop (𝓝 c) := by
    simpa only [Function.comp_def,c,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hP₀
  let z n := (crossoverSpatialCenteredDividedPrefactor k (l n) (p n) / ginibreMicroscopicDividedScale d (N n)) *
    (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal
  have hz : Tendsto z atTop (𝓝 (c*crossoverCompactTangentReturnFactor d T)) := by
    refine (hP.mul (tendsto_crossoverCompactTangentReturnFactor d hT s hs)).congr' ?_
    filter_upwards [hWidth.eventually_ge_atTop (k+2)] with n hn
    have hp : 0<p n := by unfold p d; omega
    have hWidth' : (k+1)+p n=W n := Nat.add_sub_of_le (by omega)
    have h := crossoverSpatialCenteredDividedPrefactor_mul_centerRetainedOrdinaryCoefficient k (l n) (p n) hp
    dsimp only at h
    rw [hWidth'] at h
    exact h.symm
  have hLimit := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hz).mul_const (e:ℂ)).mul_const (u:ℂ)
  have hFormula : ((c*crossoverCompactTangentReturnFactor d T:ℝ):ℂ)*(e:ℂ)*(u:ℂ) =
      crossoverCompactPrefactor d τ (ginibreFlatCompactVolumeConstant d) := by
    rw [crossoverCenterPrefactor_eq_pressure_and_edge k τ (ginibreFlatCompactVolumeConstant d)]
    unfold crossoverCompactTangentReturnFactor
    rw [ginibreUnitarySpectralHeat_one T hT]
    simp only [c,d,e,u,T,Nat.cast_add,Nat.cast_one,Complex.ofReal_mul]
    ring
  rw [hFormula] at hLimit
  exact hLimit

end NHBandPoisson
