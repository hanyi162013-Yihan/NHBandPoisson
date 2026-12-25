module

public import NHBandPoisson.GinibreHeatLocalLog
public import NHBandPoisson.GinibreHeatPeakBounds
public import NHBandPoisson.GinibreAngularDeterminantNormalization

/-! The Brownian partition relative to the Euclidean one is one
plus an error of order total time. The filtered Gaussian partition
has the exact pinned-Hessian determinant factor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem exists_ginibreHeatPeak_euclidean_relative (k : ℕ) :
    ∃ T C : ℝ, 0<T ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤T →
      |ginibreFlatCompactVolumeConstant k*(2*Real.pi*t)^((k:ℝ)^2/2)*
        ginibreUnitarySpectralHeatPeak k t-1|≤C*t := by
  obtain ⟨S,B,hS,hB,hLoc⟩ := exists_ginibreHeatAngleReadout_log_relative k
  let T := min S B⁻¹
  refine ⟨T,2*B,lt_min hS (inv_pos.mpr hB),by positivity,fun t ht htT ↦ ?_⟩
  have hθ (i : Fin k) : |(0:Fin k → ℝ) i|<ginibreHeatChartRadius k := by
    simpa only [Pi.zero_apply,abs_zero] using ginibreHeatChartRadius_pos k
  have h := hLoc t (0 : Fin k → ℝ) ht (htT.trans (min_le_left _ _)) hθ
  have hG : ginibreHeatDiagonalGaussian t (0:Fin k → ℝ)=1 := by simp [ginibreHeatDiagonalGaussian]
  dsimp only at h
  rw [ginibreHeatAngleReadout_zero,ginibreUnitarySpectralHeat_one t ht,Complex.ofReal_re,hG,mul_one,
    ginibreHeatGaussianPrefactor_eq_haarVolume k t ht,div_inv_eq_mul] at h
  simp only [Pi.zero_apply,zero_pow (show (2:ℕ)≠0 by decide),Finset.sum_const_zero,add_zero] at h
  let R := ginibreUnitarySpectralHeatPeak k t *
    (ginibreFlatCompactVolumeConstant k*(2*Real.pi*t)^((k:ℝ)^2/2))
  have hR : 0<R := h.1
  have hb : B*t≤1 := by
    have hb' : t≤1/B := by simpa only [one_div] using htT.trans (min_le_right S B⁻¹)
    exact (mul_comm B t).le.trans ((le_div_iff₀ hB).mp hb')
  have hExp := Real.abs_exp_sub_one_le (h.2.trans hb)
  rw [show Real.exp (Real.log R)=R from Real.exp_log hR] at hExp
  have he := hExp.trans (mul_le_mul_of_nonneg_left h.2 zero_le_two)
  calc
    _ = |R-1| := by unfold R; rw [mul_comm (ginibreUnitarySpectralHeatPeak k t) _]
    _ ≤ _ := by simpa only [mul_assoc] using he

theorem ginibreFilteredAngularGaussianVolume_eq (l k : ℕ) (W a d : ℝ)
    (hW : 0<W) (ha : 0<a) (hd : 0<d) :
    let L := ((l+1:ℕ):ℝ)
    let p := (k:ℝ)^2/2
    let c := ginibreFlatCompactVolumeConstant k
    let τ := 1/(W*a)
    let Δ := L^2*a^l*d^2
    d^(-(k:ℝ)^2)*(c*(2*Real.pi*τ)^p)^(l+1)/(c*(2*Real.pi*(L*τ))^p) =
      Δ^(-p)*L^p*(c*(2*Real.pi/W)^p)^l := by
  intro L p c τ Δ
  have hL : 0<L := by unfold L; positivity
  have hτ : 0<τ := by unfold τ; positivity
  have hc : 0<c := by unfold c ginibreFlatCompactVolumeConstant; positivity
  have hΔ : 0<Δ := by unfold Δ; positivity
  have hLeft : 0 < d^(-(k:ℝ)^2)*(c*(2*Real.pi*τ)^p)^(l+1)/(c*(2*Real.pi*(L*τ))^p) := by
    positivity
  have hRight : 0 < Δ^(-p)*L^p*(c*(2*Real.pi/W)^p)^l := by positivity
  apply Real.log_injOn_pos hLeft hRight
  have hVol (s : ℝ) (hs : 0<s) :
      Real.log (c*(2*Real.pi*s)^p)=Real.log c+p*(Real.log (2*Real.pi)+Real.log s) := by
    rw [Real.log_mul hc.ne' (by positivity),Real.log_rpow (by positivity),
      Real.log_mul (by positivity : 2*Real.pi≠0) hs.ne']
  have hDet : Real.log Δ = 2*Real.log L+(l:ℝ)*Real.log a+2*Real.log d := by
    unfold Δ
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num
  have hT : Real.log τ=-Real.log W-Real.log a := by
    unfold τ
    rw [one_div,Real.log_inv,Real.log_mul hW.ne' ha.ne']
    ring
  have hRef : c*(2*Real.pi/W)^p=c*(2*Real.pi*(1/W))^p := by
    congr 2
    ring
  have hRlog : Real.log (Δ^(-p)*L^p*(c*(2*Real.pi/W)^p)^l) =
      (-p)*Real.log Δ+p*Real.log L+(l:ℝ)*(Real.log c+p*(Real.log (2*Real.pi)-Real.log W)) := by
    rw [Real.log_mul (by positivity : Δ^(-p)*L^p≠0) (by positivity),
      Real.log_mul (by positivity : Δ^(-p)≠0) (by positivity),
      Real.log_rpow hΔ,Real.log_rpow hL,Real.log_pow,hRef,hVol (1/W) (by positivity),
      one_div,Real.log_inv]
    ring
  rw [hRlog,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity : d^(-(k:ℝ)^2)≠0) (by positivity),
    Real.log_rpow hd,Real.log_pow,hVol τ hτ,hVol (L*τ) (mul_pos hL hτ),
    Real.log_mul hL.ne' hτ.ne',hT,hDet,Nat.cast_succ]
  unfold p
  ring

end NHBandPoisson
