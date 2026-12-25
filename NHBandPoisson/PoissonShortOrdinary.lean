module

public import NHBandPoisson.PoissonColumnSharpRatio
public import NHBandPoisson.PoissonTiltMixture
public import NHBandPoisson.PoissonShortGibbs

/-! Large powers of the ordinary column ratio. At a fixed share the
logarithmic prefactor has a width-independent Lipschitz constant.
We apply the dilation estimate there, then integrate the bound over
the share and the two branches before passing to the inverse matrix. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ} {δ : ℝ}

theorem poisson_ordinary_branch_moment (hW : 320 ≤ W) (r j : Fin (n+1)) (b : Bool)
    {q p u : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*(W:ℝ))
    (hp : |p| ≤ (W:ℝ)/16) (hu : u ∈ Icc (0:ℝ) 1) :
    let μ := growingDensityPinnedBranchTiltedMeasure W r b q u
    (∫⁻ y, probeTiltTest r j p y ∂μ) ≤
      ENNReal.ofReal (Real.exp (20*W*((n+1:ℕ):ℝ))) * μ univ := by
  intro μ
  let H (y : Fin n → ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r b q y)
  let Q := growingDensityPinEnergyCoefficient r q u
  let F := openPathGibbsWeight Q W H
  let c := ENNReal.ofReal (Real.exp ((W:ℝ)*u*q))
  have hH : Measurable H := (continuous_log_growingDensityPinnedBranchPrefactor (by omega)
    r b hq.1 hδ hq.2 hw).measurable
  have hμ : μ = c • volume.withDensity F := growingDensityPin_withDensity_exp_eq r q u W volume hH
  have hm : Measurable F := measurable_openPathGibbsWeight Q W hH
  have hQ (i) : Q i ∈ Icc (0:ℝ) 1 :=
    growingDensityPinEnergyCoefficient_mem_Icc r i ⟨hq.1,hq.2.trans (by linarith)⟩ hu
  have hw' : (320:ℝ) ≤ W := by exact_mod_cast hW
  have hDiff (x : Fin n → ℝ) : H x - H ((1/8:ℝ) • x) ≤ (W:ℝ)/16 * ∑ i, |x i| := by
    refine (log_growingDensityPinnedBranchPrefactor_sub_le (by omega) r b
      hq.1 hδ hq.2 hw _ _).trans ?_
    refine mul_le_mul (by linarith) (Finset.sum_le_sum ?_)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [show x i - 1/8*x i = 7/8*x i by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/8)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
  rw [hμ,lintegral_smul_measure,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _ hm (measurable_probeTiltTest r j p),mul_left_comm _ c]
  exact mul_le_mul' le_rfl (poisson_short_gibbs hQ (by linarith) hH hDiff r j hp)

theorem poisson_ordinary_mixture_moment (k : ℕ) (hW : 320 ≤ k+2)
    (r j : Fin (n+1)) (b : Bool) {q p : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hw : 12 ≤ δ*((k+2:ℕ):ℝ)) (hp : |p| ≤ ((k+2:ℕ):ℝ)/16) :
    let μ := probeBranchMixture k r b q
    (∫⁻ y, probeTiltTest r j p y ∂μ) ≤
      ENNReal.ofReal (Real.exp (20*((k+2:ℕ):ℝ)*((n+1:ℕ):ℝ))) * μ univ := by
  intro μ
  have hK := measurable_probeBranchKernel k r b hδ hq (by omega) hw
  unfold μ probeBranchMixture
  rw [Measure.lintegral_bind hK.aemeasurable (measurable_probeTiltTest r j p).aemeasurable,
    Measure.bind_apply MeasurableSet.univ hK.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [probeBranchKernel,lintegral_smul_measure,Measure.smul_apply,smul_eq_mul,
    smul_eq_mul,mul_left_comm (ENNReal.ofReal (Real.exp _))]
  exact mul_le_mul' le_rfl (poisson_ordinary_branch_moment hW r j b hδ hq hw hp
    (Ioo_subset_Icc_self hu))


theorem poisson_ordinary_marginal_moment (k : ℕ) (hW : 320 ≤ k+2)
    (r j : Fin (n+1)) {w : ℂ} {p : ℝ} (hδ : 0 < δ) (hq : ‖w‖^2 ∈ Icc 0 (1-δ))
    (hw : 12 ≤ δ*((k+2:ℕ):ℝ)) (hp : |p| ≤ ((k+2:ℕ):ℝ)/16) :
    (∫⁻ y, probeTiltTest r j p y ∂growingDensityPinnedMarginalMeasure k r (‖w‖^2)) ≤
      ENNReal.ofReal (Real.exp (20*((k+2:ℕ):ℝ)*((n+1:ℕ):ℝ))) := by
  let ν := growingDensityPinnedMarginalBase k r (‖w‖^2)
  let C := ENNReal.ofReal (Real.exp (20*((k+2:ℕ):ℝ)*((n+1:ℕ):ℝ)))
  have hm : (∫⁻ y, probeTiltTest r j p y ∂ν) ≤ C * ν univ := by
    unfold ν
    rw [probeMarginal_eq_mixtures k (by omega) r hδ hq hw,lintegral_smul_measure,
      Measure.smul_apply,smul_eq_mul,smul_eq_mul,lintegral_add_measure,
      Measure.add_apply,mul_left_comm C,mul_add C]
    exact mul_le_mul' le_rfl (add_le_add
      (poisson_ordinary_mixture_moment k hW r j false hδ hq hw hp)
      (poisson_ordinary_mixture_moment k hW r j true hδ hq hw hp))
  obtain ⟨h0,ht⟩ := growingDensityPinnedMarginalBase_ne_zero_ne_top k w r hδ hq (by exact_mod_cast hw)
  rw [growingDensityPinnedMarginalMeasure,lintegral_smul_measure,smul_eq_mul]
  exact (mul_le_mul' le_rfl hm).trans_eq (by
    rw [mul_left_comm _ C,ENNReal.inv_mul_cancel h0 ht,mul_one])


/-- The bound is exponential in the total number of sites. Unlike the
sharp small-power bound this estimate does not restrict the path length. -/
theorem poisson_ordinary_moment_width (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → ∀ w ∈ bulk δ, ∀ i : Site W n,
    ∀ j : Fin n, ∀ p : ℝ, |p| ≤ (W:ℝ)/16 →
    (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i j (shiftedBandMatrix X w) ^ (2*p))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (Real.exp (20*(W:ℝ)*n)) := by
  obtain ⟨M,hM⟩ := probeRatio_width hδ 0
  filter_upwards [eventually_ge_atTop 320,eventually_ge_atTop M] with W hW hW' n hn w hw i j p hp
  have hwide := (hM W hW').2.1
  obtain ⟨k,rfl⟩ : ∃ k, W=k+2 := ⟨W-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, n=l+1 := ⟨n-1,by omega⟩
  have hq : ‖w‖^2 ∈ Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,hw⟩
  have h := poisson_ordinary_marginal_moment k hW i.1 j hδ hq hwide hp
  rw [← probeKernelIncrement_law k w i.1 i.2 hδ hq (by exact_mod_cast hwide)
    (measurable_probeTiltTest i.1 j p)] at h
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
  have hW₀ : 0 < k+2 := by omega
  filter_upwards [ae_poisson_inverse_column_ratio w i j,
    ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW₀ w i] with X he hX
  have hm := blockMass_pos_of_coords_ne_zero hW₀ _ hX
  rw [he p]
  unfold openColumnLogRatio probeTiltTest
  dsimp only
  rw [probeLogRatio_kernel hm,Real.log_div (hm _).ne' (hm _).ne']

/-- On every bounded range of lengths the power W/8 controls the price
of changing an end shift. -/
theorem poisson_short_ordinary_moment (hδ : 0 < δ) (_hδ' : δ < 1) (m : ℕ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ m → ∀ w ∈ bulk δ,
    ∀ i : Site W n, ∀ j : Fin n,
    (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i j (shiftedBandMatrix X w) ^ ((W:ℝ)/8))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (Real.exp (C*W)) := by
  refine ⟨20*((m:ℝ)+1),by positivity,?_⟩
  filter_upwards [poisson_ordinary_moment_width hδ] with W hW n hn hn' w hw i j
  have h := hW n (by omega) w hw i j ((W:ℝ)/16) (abs_of_nonneg (by positivity)).le
  rw [show (2:ℝ)*(W/16) = (W:ℝ)/8 by ring] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [mul_right_comm (20:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one)) (by norm_num)) (by positivity)

end NHBandPoisson
