module

public import NHBandPoisson.CrossoverCenterFactorialWindowLimit
public import NHBandPoisson.BandFactorialDensityTransfer
public import NHBandPoisson.SchurFlagUnfoldedDensity

/-! Exact finite factorial densities and their (L^1) convergence on bounded windows. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "Z[" k "]" => Fin (k+1)→ℂ

set_option maxHeartbeats 7500000 in
theorem crossoverCenterMicroscopicFactorialIntensity_eq_withDensity (k l p : ℕ) :
    crossoverCenterMicroscopicFactorialIntensity k l ((k+1)+p) =
      (windowTupleMeasure volume (k+1)).withDensity
        (fun ξ ↦ ENNReal.ofReal (crossoverCenterFiniteFactorialDensity k l p ξ)) := by
  let W := (k+1)+p
  let N := W*(l+1)
  let m := N-(k+1)
  let s := Real.sqrt ((l+1:ℝ)*(W:ℝ))
  let d := crossoverCenterFiniteResponseOrdering k l p
  have hk : k+1≤W := Nat.le_add_right _ _
  have hW : 0<W := (Nat.succ_pos k).trans_le hk
  have hN : 0<N := Nat.mul_pos hW (Nat.succ_pos _)
  have hN' : (l+1:ℝ)*(W:ℝ)=(N:ℝ) := by unfold N; push_cast; ring
  have hSize : (l+1)*W=(N-1)+1 := by rw [Nat.mul_comm]; change N=N-1+1; omega
  have hCard : (k+1)+m=N := Nat.add_sub_of_le (hk.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hRank : (k+1)+m=(N-1)+1 := by omega
  have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
  let q := schurFlagRingPivots d hk
  have hLaw := bandSpectralFactorialIntensity_eq_withDensity_ofReal_unfoldedFlagFormula
    hSize hRank hW hk hs 0
  change crossoverCenterMicroscopicFactorialIntensity k l W =
    (windowTupleMeasure volume (k+1)).withDensity
      (fun ξ ↦ ENNReal.ofReal (schurFlagUnfoldedFlagDensity d q s 0 ξ).toReal) at hLaw
  rw [hLaw]
  congr 1
  funext ξ
  congr 1
  have hScale : (fun i : Fin (k+1) ↦ (0:ℂ)+s⁻¹ • ξ i) =
      crossoverSpatialMicroscopicScale l W • ξ := by
    funext i
    simp [s,crossoverSpatialMicroscopicScale,Complex.real_smul]
  have hExp : (k+1)*((k+1)+1)=2*((k+1)+ginibreTriangularDimension (k+1)) := by
    have h := two_mul_ginibreTriangularDimension_add (k+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hS : s^2=(N:ℝ) := by unfold s; rw [hN',Real.sq_sqrt (Nat.cast_nonneg _)]
  have hPow : s⁻¹^((k+1)*((k+1)+1))=(N:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1)) := by
    rw [hExp,pow_mul,inv_pow,hS]
  have hCal := inverse_power_mul_ginibreMicroscopicDividedScale (k+1) hN
  have hDen := ginibreMicroscopicDividedScale_pos (k+1) hN
  have hResp := crossoverSpatialFiniteDividedHaarTest_one_eq_finiteFlagFormula k l m p d hCard ξ
  change crossoverCenterFiniteResponse k l p d ξ =
    (schurFlagFiniteDividedDensity d q (crossoverSpatialMicroscopicScale l W • ξ)).toReal /
      ginibreMicroscopicDividedScale (k+1) N at hResp
  unfold schurFlagUnfoldedFlagDensity crossoverCenterFiniteFactorialDensity crossoverCenterFactorialDensity
  rw [hScale,hPow,hResp,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by unfold squaredVandermonde; positivity)]
  unfold squaredVandermonde
  have hNorm := (eq_div_iff hDen.ne').2 hCal
  rw [hNorm]
  ring

theorem continuous_crossoverCenterFiniteFactorialDensity (k l p : ℕ) (hL : 3≤l+1)
    (hW : schurFlagRegularityMinWidth (k+1)≤(k+1)+p) :
    Continuous (crossoverCenterFiniteFactorialDensity k l p) := by
  have hV : Continuous (Matrix.vandermonde : Z[k]→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :=
    continuous_matrix fun i j ↦ (continuous_apply i).pow j.val
  unfold crossoverCenterFiniteFactorialDensity crossoverCenterFactorialDensity
  exact ((hV.matrix_det.norm.pow 2).mul (continuous_crossoverCenterFiniteResponse k l p hL hW)).div_const _

theorem tendsto_integral_abs_crossoverCenterWindowDensityDefect
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ ∫ ξ,
      |crossoverCenterFiniteFactorialDensity k (l n) (W n-(k+1)) ξ-
        crossoverCenterCanonicalFactorialDensity k hτ ξ| ∂windowTupleMeasure (volume.restrict B) (k+1))
      atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hBound.subset_closedBall (0:ℂ)
  let σ : Measure ℂ := volume.restrict B
  let μ := windowTupleMeasure σ (k+1)
  let K := windowTupleSet (Metric.closedBall (0:ℂ) R) (k+1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hR))
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin (k+1) ↦ σ)))
  have hMem : ∀ᵐ ξ ∂μ,ξ∈K := by
    change ∀ᵐ ξ ∂windowTupleMeasure (volume.restrict B) (k+1),ξ∈K
    rw [windowTupleMeasure_restrict_volume]
    filter_upwards [ae_restrict_mem (measurableSet_windowTupleSet hB (k+1))
      (μ:=windowTupleMeasure volume (k+1))] with ξ hξ
    exact fun i hi ↦ hR (hξ i hi)
  let F n := crossoverCenterFiniteFactorialDensity k (l n) (W n-(k+1))
  let C := crossoverCenterCanonicalFactorialDensity k hτ
  have hLim := tendstoLocallyUniformly_crossoverCenterFiniteFactorialDensity k l W hl hW hτ hRatio
  have hKlim : TendstoUniformlyOn F C atTop K :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hLim) K hK
  change Tendsto (fun n ↦ ∫ ξ, |F n ξ-C ξ| ∂μ) atTop (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(μ.real univ+1)
  have hδ : 0<δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hKlim δ hδ] with n hn
  have hBd : ∀ᵐ ξ ∂μ,‖|F n ξ-C ξ|‖≤δ := by
    filter_upwards [hMem] with ξ hξ
    simpa only [Real.norm_eq_abs,abs_abs,Real.dist_eq,abs_sub_comm] using (hn ξ hξ).le
  rw [dist_zero_right]
  refine (norm_integral_le_of_norm_le_const hBd).trans_lt ?_
  unfold δ
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith [mul_pos hε (show (0:ℝ)<1 by norm_num)]

end NHBandPoisson
