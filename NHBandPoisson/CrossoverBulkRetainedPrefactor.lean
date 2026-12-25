module

public import NHBandPoisson.CrossoverSpatialDividedPrefactorLimit
public import NHBandPoisson.CrossoverCompactTangentReturn
public import NHBandPoisson.CrossoverBulkCompactHeatSchedule

/-! The angular normalization at a moving bulk point has the same
finite width correction as at the center. The remaining factor is the
heat return at the effective bulk time. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def crossoverBulkRetainedAngularCoefficient (k l : ℕ) (q t : ℝ) : ℝ≥0∞ :=
  let D := crossoverCompactCyclicLinearJacobian k l q*(ginibreHeatGaussianPrefactor k t)^(l+1)
  ginibreSpectralHeatKernel k ((l+1:ℝ)*t) 1*ENNReal.ofReal D⁻¹

theorem toReal_crossoverBulkRetainedAngularCoefficient (k l : ℕ) {q W t : ℝ}
    (hq : 0≤q) (hq' : q<1) (hW : 0<W) (ht : t=1/(W*(2*(1-q)/3))) :
    (crossoverBulkRetainedAngularCoefficient k l q t).toReal=
      ginibreAngularGaussianVolume k l q W*crossoverCompactTangentReturnFactor k ((l+1:ℝ)*t) := by
  have ht₀ : 0<t := by rw [ht]; positivity
  let T := (l+1:ℝ)*t
  have hT : 0<T := by unfold T; positivity
  let D := crossoverCompactCyclicLinearJacobian k l q*(ginibreHeatGaussianPrefactor k t)^(l+1)
  have hD : 0<D := mul_pos (crossoverCompactCyclicLinearJacobian_pos hq hq')
    (pow_pos (ginibreHeatGaussianPrefactor_pos _ _ ht₀) _)
  have hG := ginibreHeatGaussianPrefactor_pos k T hT
  have hP := ginibreUnitarySpectralHeatPeak_pos k T hT
  change (ginibreSpectralHeatKernel k T 1*ENNReal.ofReal D⁻¹).toReal=_
  rw [ginibreSpectralHeatKernel_one _ hT,ENNReal.toReal_mul,ENNReal.toReal_ofReal hP.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le),ginibreAngularGaussianVolume_eq_heatPrefactors k l hq hq' hW ht,
    crossoverCompactTangentReturnFactor_eq_heatRatio k hT]
  change ginibreUnitarySpectralHeatPeak k T*D⁻¹ =
    (ginibreHeatGaussianPrefactor k T/D)*(ginibreUnitarySpectralHeatPeak k T/ginibreHeatGaussianPrefactor k T)
  field_simp [hD.ne',hG.ne']

theorem ginibreAngularGaussianVolume_ratio_eq_center (k l : ℕ) {q v w : ℝ}
    (hD : 0<ginibreTangentFourierDeterminant l q) :
    ginibreAngularGaussianVolume k l q w/ginibreAngularGaussianVolume k l q v=
      ginibreAngularGaussianVolume k l 0 w/ginibreAngularGaussianVolume k l 0 v := by
  let m := (k:ℝ)^2/2
  let c := (ginibreTangentFourierDeterminant l q)^(-m)
  let c₀ := (ginibreTangentFourierDeterminant l 0)^(-m)
  let K (u : ℝ) := ((l+1:ℕ):ℝ)^m*(ginibreFlatCompactVolumeConstant k*(2*Real.pi/u)^m)^l
  have hD₀ := ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
    zero_lt_one le_rfl (by norm_num) l
  have hF (q u : ℝ) : ginibreAngularGaussianVolume k l q u =
      (ginibreTangentFourierDeterminant l q)^(-m)*K u := by
    unfold ginibreAngularGaussianVolume K m
    rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant,mul_assoc]
  have hc : 0<c := Real.rpow_pos_of_pos hD _
  have hc₀ : 0<c₀ := Real.rpow_pos_of_pos hD₀ _
  rw [hF q w,hF q v,hF 0 w,hF 0 v]
  change c*K w/(c*K v)=c₀*K w/(c₀*K v)
  rw [mul_div_mul_left _ _ hc.ne',mul_div_mul_left _ _ hc₀.ne']

theorem crossoverBulkRetainedAngularCoefficient_cancel_width (k l p : ℕ) (hp : 0<p)
    {q δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ) :
    let W := (k+1)+p
    let t := crossoverBulkCompactHeatStep (W:ℝ) q
    let T := (l+1:ℝ)*t
    Real.exp ((((k+1:ℕ):ℝ)^2/2)*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ))) *
      ((crossoverBulkRetainedAngularCoefficient (k+1) l q t).toReal /
        ginibreAngularGaussianVolume (k+1) l q (p:ℝ)) =
      crossoverCompactTangentReturnFactor (k+1) T := by
  intro W t T
  have hq' := hBulk.trans_lt (sub_lt_self _ hδ)
  have hW : 0<(W:ℝ) := by unfold W; positivity
  have hD := ginibreTangentFourierDeterminant_pos hq hδ hδ₁ hBulk l
  have ht : t=1/((W:ℝ)*(2*(1-q)/3)) := by
    unfold t crossoverBulkCompactHeatStep
    field_simp [(sub_pos.mpr hq').ne',hW.ne']
  rw [toReal_crossoverBulkRetainedAngularCoefficient (k+1) l hq hq' hW ht]
  let c := (((k+1:ℕ):ℝ)^2/2)*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ))
  let U := crossoverCompactTangentReturnFactor (k+1) T
  let V (x : ℝ) := ginibreAngularGaussianVolume (k+1) l q x
  change Real.exp c*(V W*U/V p)=U
  rw [mul_comm (V W) U,mul_div_assoc,show V W/V p=
      ginibreAngularGaussianVolume (k+1) l 0 (W:ℝ)/ginibreAngularGaussianVolume (k+1) l 0 (p:ℝ) from
    ginibreAngularGaussianVolume_ratio_eq_center _ _ hD,
    ginibreCenteredAngularGaussianVolume_ratio k l (Nat.cast_pos.mpr hp) hW]
  have h : (-(((k+1:ℕ):ℝ)^2/2))*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ)) = -c := by unfold c; ring
  rw [h,mul_comm U,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end NHBandPoisson
