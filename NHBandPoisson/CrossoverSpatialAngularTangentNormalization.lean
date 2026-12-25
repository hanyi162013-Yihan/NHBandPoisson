module

public import NHBandPoisson.CrossoverCompactAngularDefectLimit
public import NHBandPoisson.CrossoverCompactTangentReturn
public import NHBandPoisson.GinibreRetainedPrefactorCancellation

/-! The exact compact tangent units used for spatial defect estimates agree
with the Gaussian prefactor in the closed heat bridge transport. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

theorem crossoverCompactAngularTangentVolume_eq_ofReal_gaussianVolume (k l W : ℕ) (hW : 0 < W) :
    crossoverCompactAngularTangentVolume k l W =
      ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) l 0 (W:ℝ)) := by
  let d := (k+1)*(k+1)
  let T := ginibreTangentFourierDeterminant l 0
  let A := ginibreFlatCompactVolumeConstant (k+1)
  let v := Real.sqrt (2*Real.pi/(W:ℝ))
  have hW' : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  have hT : 0 < T := ginibreTangentFourierDeterminant_pos (δ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) l
  have hA : 0 < A := Real.exp_pos _
  have hv : 0 < v := by unfold v; positivity
  have hL : 0 < (l+1:ℝ) := by positivity
  have hS : 0 < Real.sqrt (T/(l+1:ℝ)) := Real.sqrt_pos_of_pos (div_pos hT hL)
  rw [crossoverCompactAngularTangentVolume,← ginibreScalarTangentPartition_eq_lintegral_free,
    ginibreScalarTangentPartition_eq_pinnedDet (δ:=1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hW', det_ginibrePinnedTangentHessian, card_ginibreHermitianComponent]
  change ENNReal.ofReal A^l * ENNReal.ofReal ((Real.sqrt (T/(l+1:ℝ)))⁻¹*v^l)^d = _
  rw [← ENNReal.ofReal_pow hA.le, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold ginibreAngularGaussianVolume
  rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant]
  simp only [Nat.cast_succ]
  change A^l*((Real.sqrt (T/(l+1:ℝ)))⁻¹*v^l)^d =
    T^(-(((k+1:ℝ)^2)/2))*(l+1:ℝ)^(((k+1:ℝ)^2)/2)*
      (A*(2*Real.pi/(W:ℝ))^(((k+1:ℝ)^2)/2))^l
  have hDim : (d:ℝ) = (k+1:ℝ)^2 := by unfold d; push_cast; ring
  have hLeft : 0 < A^l*((Real.sqrt (T/(l+1:ℝ)))⁻¹*v^l)^d := by positivity
  have hRight : 0 < T^(-(((k+1:ℝ)^2)/2))*(l+1:ℝ)^(((k+1:ℝ)^2)/2)*
      (A*(2*Real.pi/(W:ℝ))^(((k+1:ℝ)^2)/2))^l := by positivity
  apply Real.log_injOn_pos hLeft hRight
  rw [Real.log_mul (by positivity : A^l ≠ 0) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (inv_ne_zero hS.ne') (pow_ne_zero _ hv.ne'), Real.log_inv, Real.log_sqrt,
    Real.log_div hT.ne' hL.ne', Real.log_pow,
    Real.log_mul (by positivity : T^(-(((k+1:ℝ)^2)/2))*(l+1:ℝ)^(((k+1:ℝ)^2)/2) ≠ 0) (by positivity),
    Real.log_mul (by positivity : T^(-(((k+1:ℝ)^2)/2)) ≠ 0) (by positivity),
    Real.log_rpow hT, Real.log_rpow hL, Real.log_pow, Real.log_mul hA.ne' (by positivity),
    Real.log_rpow (by positivity : 0 < 2*Real.pi/(W:ℝ)), hDim]
  · unfold v
    rw [Real.log_sqrt (by positivity)]
    ring
  · exact div_nonneg hT.le hL.le

theorem ginibreAngularGaussianVolume_eq_heatPrefactors (k l : ℕ) {q W t : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (ht : t = 1/(W*(2*(1-q)/3))) :
    ginibreAngularGaussianVolume k l q W =
      ginibreHeatGaussianPrefactor k ((l+1:ℝ)*t) /
      (crossoverCompactCyclicLinearJacobian k l q*(ginibreHeatGaussianPrefactor k t)^(l+1)) := by
  let a := 2*(1-q)/3
  let b := ginibreAngularIncrementWeight q
  let d := (1-b)^(l+1)-(-b)^(l+1)
  let C := crossoverCompactCyclicLinearJacobian k l q
  let p := (k:ℝ)^2/2
  let g (s : ℝ) := ginibreFlatCompactVolumeConstant k*(2*Real.pi*s)^p
  have ha : 0 < a := by unfold a; linarith
  have hd : 0 < d := by
    have h := crossoverCompactCyclicLinearJacobian_pos (k:=1) (l:=l) hq hq'
    simpa [crossoverCompactCyclicLinearJacobian,d,b] using h
  have ht' : 0 < t := ht ▸ (by positivity : 0 < 1/(W*a))
  have hG (s : ℝ) (hs : 0 < s) : 0 < g s := by unfold g ginibreFlatCompactVolumeConstant; positivity
  have hDet : (ginibreAngularHessianNonconstant l q).det.re=((l+1:ℕ):ℝ)^2*a^l*d^2 := by
    have he := det_ginibreAngularHessianNonconstant_eq_filter l q hq hq'
    dsimp only at he
    rw [det_ginibreCyclicFilterMatrix] at he
    exact congrArg Complex.re he
  have hJ : d^(-(k:ℝ)^2) = C⁻¹ := by
    rw [Real.rpow_neg hd.le,show (k:ℝ)^2=((k*k:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    rfl
  have he := ginibreFilteredAngularGaussianVolume_eq l k W a d hW ha hd
  dsimp only at he
  rw [← ht,hJ] at he
  rw [ginibreHeatGaussianPrefactor_eq_haarVolume k t ht',
    ginibreHeatGaussianPrefactor_eq_haarVolume k _ (by positivity)]
  unfold ginibreAngularGaussianVolume
  rw [hDet, ← he, Nat.cast_succ, inv_pow]
  change C⁻¹*(g t)^(l+1)/g ((l+1:ℝ)*t) =
    (g ((l+1:ℝ)*t))⁻¹/(C*((g t)^(l+1))⁻¹)
  have hC : 0 < C := crossoverCompactCyclicLinearJacobian_pos hq hq'
  have hgt := (hG t ht').ne'
  have hgL := (hG ((l+1:ℝ)*t) (by positivity)).ne'
  field_simp [hC.ne',hgt,hgL]

end NHBandPoisson
