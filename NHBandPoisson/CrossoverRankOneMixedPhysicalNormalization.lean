module

public import NHBandPoisson.CrossoverRankOneMixedPhysicalRegularBound
public import NHBandPoisson.CrossoverRankOnePhysicalRegularWinding
public import NHBandPoisson.CrossoverMixedTangentPartition
public import NHBandPoisson.CrossoverScalarDefectNormalizedMass
public import NHBandPoisson.GinibreFlatScalarCalibration

/-! The separate-energy flat units compare to the matched tangent
normalization with exactly the difference of the two radial energies. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem crossoverRankOneMixedPhysicalScale_le_normalization
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (l k : ℕ) (a z : ℂ)
    (ha : δ≤1-‖a‖^2) (hz : δ≤1-‖z‖^2) :
    let L := ((l+1:ℕ):ℝ)
    let W := (k+1:ℝ)
    let q := ‖a‖^2
    let q' := ‖z‖^2
    crossoverRankOneMixedPhysicalScale l k a z ≤
      crossoverRankOnePhysicalNormalization l k a*
        Real.exp (L*W*(q'-q))*
        Real.exp ((l:ℝ)*|q'-q|/min (2/3) (2*δ)) := by
  intro L W q q'
  let Z := (ginibreScalarTangentPartition l q W).toReal
  let Z' := (ginibreScalarTangentPartition l q' W).toReal
  let γ := crossoverRadialGammaConstant k W q
  let γ' := crossoverRadialGammaConstant k W q'
  let D := ginibreTangentFourierDeterminant l q
  let U := (l:ℝ)*|q'-q|/min (2/3) (2*δ)
  have hW : 0<W := by unfold W; positivity
  have hq : q≤1-δ := by unfold q; linarith only [ha]
  have hq' : q'≤1-δ := by unfold q'; linarith only [hz]
  have hq₀ : q<1 := hq.trans_lt (sub_lt_self _ hδ)
  have hD : 0<D := ginibreTangentFourierDeterminant_pos (sq_nonneg _) hδ hδ₁ hq l
  obtain ⟨h0,h0'⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top (sq_nonneg ‖a‖) hδ hδ₁ hq hW l
  obtain ⟨h1,h1'⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top (sq_nonneg ‖z‖) hδ hδ₁ hq' hW l
  have hZ : 0<Z := by unfold Z; rw [ginibreScalarTangentPartition_eq_lintegral_free]; exact ENNReal.toReal_pos h0 h0'
  have hZ' : 0<Z' := by unfold Z'; rw [ginibreScalarTangentPartition_eq_lintegral_free]; exact ENNReal.toReal_pos h1 h1'
  have hLog : |Real.log Z'-Real.log Z|≤U :=
    abs_log_ginibreScalarTangentPartition_sub_le hδ hδ₁ (sq_nonneg ‖a‖) (sq_nonneg ‖z‖) hq hq' hW l
  have hZratio : Z'≤Z*Real.exp U := by
    have h := Real.exp_le_exp.mpr ((le_abs_self _).trans hLog)
    rw [Real.exp_sub,Real.exp_log hZ',Real.exp_log hZ] at h
    exact (div_le_iff₀ hZ).mp h |>.trans_eq (mul_comm _ _)
  have hγ : γ'=γ*Real.exp (W*(q'-q)) := by
    unfold γ' γ crossoverRadialGammaConstant
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hγ' : 0≤γ' := by unfold γ' crossoverRadialGammaConstant; positivity
  have hRad : γ'^(l+1)=γ^(l+1)*Real.exp (L*W*(q'-q)) := by
    rw [hγ,mul_pow,← Real.exp_nat_mul]
    congr 2
    unfold L
    ring
  let F := ‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖
  have hF : L^2*F≤D := by
    have h := congrArg (fun c : ℂ ↦ ‖c‖) (ginibreFlatAugmentedSiteEdge_scalar_calibration (l:=l) a hq₀)
    have hq1 : 0<1-q := sub_pos.mpr hq₀
    have hC : L^2*F*((3/2:ℝ)*(1-q)⁻¹)=D := by
      simpa only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,norm_inv,
        Complex.norm_div,Complex.norm_ofNat,Real.norm_of_nonneg hq1.le,
        Real.norm_of_nonneg hD.le,L,F,q,D] using h
    have hFactor : 1≤(3/2:ℝ)*(1-q)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hq1).mpr (by nlinarith only [sq_nonneg ‖a‖])
    rw [← hC]
    exact le_mul_of_one_le_right (by unfold F; positivity) hFactor
  change L^2*F*γ'^(l+1)*Z*Z' ≤ D*γ^(l+1)*Z^2*Real.exp (L*W*(q'-q))*Real.exp U
  calc
    _ ≤ D*γ'^(l+1)*Z*(Z*Real.exp U) := by gcongr
    _ = _ := by rw [hRad]; ring

end NHBandPoisson
