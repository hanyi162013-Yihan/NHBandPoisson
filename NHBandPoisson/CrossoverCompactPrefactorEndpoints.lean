module

public import NHBandPoisson.CrossoverCompactHeatMixing
public import NHBandPoisson.CrossoverRankTwoHeatPrefactor
public import NHBandPoisson.GinibreHeatPeakBounds

/-! The positive-chamber drift cancels the Weyl shift in the short-time
compact prefactor. At long time the heat peak contributes a factor
tending to one. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem crossoverCompactPrefactor_eq_heatPeak_ratio (k : ℕ) {τ : ℝ} (hτ : 0<τ) :
    let T := crossoverBrownianTime τ
    crossoverCompactPrefactor k τ (ginibreFlatCompactVolumeConstant k)=
      ((ginibreUnitarySpectralHeatPeak k T/ginibreHeatAnglePrefactor k T:ℝ):ℂ) := by
  intro T
  have hT : 0<T := by dsimp [T,crossoverBrownianTime]; positivity
  have hc : 0<ginibreFlatCompactVolumeConstant k := Real.exp_pos _
  have hP : 0<(2*Real.pi*T)^((k:ℝ)^2/2) := Real.rpow_pos_of_pos (by positivity) _
  have hW : -(τ*(k:ℝ)*((k:ℝ)^2-1)/16)= -(T*ginibreWeylZeroEnergy k/2) := by
    rw [ginibreWeylZeroEnergy_closed]
    dsimp only [T,crossoverBrownianTime]
    ring
  unfold crossoverCompactPrefactor
  change ((_ : ℝ):ℂ)*ginibreUnitarySpectralHeat k T 1=_
  rw [ginibreUnitarySpectralHeat_one _ hT,← Complex.ofReal_mul,Complex.ofReal_inj]
  rw [show -τ*(k:ℝ)*((k:ℝ)^2-1)/16= -(T*ginibreWeylZeroEnergy k/2) by linarith only [hW],
    Real.exp_neg,ginibreHeatAnglePrefactor,ginibreHeatGaussianPrefactor_eq_haarVolume k T hT]
  field_simp
  exact mul_comm _ _

theorem exists_norm_crossoverCompactPrefactor_sub_one_short_time (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ → τ≤2/3 →
      ‖crossoverCompactPrefactor k τ (ginibreFlatCompactVolumeConstant k)-1‖≤C*Real.exp (-1/(3*τ)) := by
  obtain ⟨C,hC,H⟩ := exists_ginibreUnitarySpectralHeatPeak_relative k
  refine ⟨C,hC,fun τ hτ ht ↦ ?_⟩
  rw [crossoverCompactPrefactor_eq_heatPeak_ratio k hτ,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have he : 2*crossoverBrownianTime τ=3*τ := by unfold crossoverBrownianTime; ring
  simpa only [he] using H (crossoverBrownianTime τ) (by unfold crossoverBrownianTime; positivity)
    (by unfold crossoverBrownianTime; linarith)

theorem tendsto_crossoverCompactPrefactor_zero (k : ℕ) :
    Tendsto (fun τ ↦ crossoverCompactPrefactor k τ (ginibreFlatCompactVolumeConstant k)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C,_,H⟩ := exists_norm_crossoverCompactPrefactor_sub_one_short_time k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hi := (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).atTop_div_const (by norm_num : (0:ℝ)<3)
  have hExp := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hi).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _
    (show Tendsto (fun τ : ℝ ↦ C*Real.exp (-1/(3*τ))) (𝓝[>] 0) (𝓝 0) by
      convert hExp using 1 <;> simp [div_eq_mul_inv,mul_comm])
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (by norm_num : (0:ℝ)<2/3)).filter_mono nhdsWithin_le_nhds] with τ hτ ht
  exact H τ hτ ht

theorem tendsto_crossoverCompactPrefactor_normalized_atTop {k : ℕ} (hk : 0<k) {c : ℝ} (hc : 0<c) :
    Tendsto (fun τ ↦ crossoverCompactPrefactor k τ c /
      ((c*(2*Real.pi*crossoverBrownianTime τ)^((k:ℝ)^2/2)*
        Real.exp (-τ*k*((k:ℝ)^2-1)/16):ℝ):ℂ)) atTop (𝓝 1) := by
  have hT : Tendsto crossoverBrownianTime atTop atTop :=
    ((tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3))).atTop_div_const (by norm_num)
  have h := ((continuous_eval_const (1:ComplexUnitary (Fin k))).tendsto
    (1:C(ComplexUnitary (Fin k),ℂ))).comp ((tendsto_ginibreUnitarySpectralHeat_atTop hk).comp hT)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
  have ht : 0<crossoverBrownianTime τ := by unfold crossoverBrownianTime; positivity
  have hn : (c*(2*Real.pi*crossoverBrownianTime τ)^((k:ℝ)^2/2)*Real.exp (-τ*k*((k:ℝ)^2-1)/16):ℝ)≠0 := by positivity
  exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hn)).symm

end NHBandPoisson
