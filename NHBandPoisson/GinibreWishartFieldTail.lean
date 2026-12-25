module

public import NHBandPoisson.GinibreWishartNormTail
public import NHBandPoisson.GinibreWishartQuadraticMoments
public import NHBandPoisson.GinibreScalarReferenceChart
public import NHBandPoisson.GinibreFrameMassJacobian

/-! The translated Wishart field has an exponential tube tail even
after multiplication by a polynomial of degree proportional to the
number of sites. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem lintegral_ginibreWishart_field_one_add_norm_pow_le
    {J : Type*} [Fintype J] [Nonempty J] (W : ℕ) (hk : 0<k) (hkw : k≤W)
    (p : ℕ) (hp : 2*p≤W) :
    (∫⁻ R : J→M[k],ENNReal.ofReal ((1+‖R‖)^p)
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤
      (Fintype.card J:ℝ≥0∞)*ENNReal.ofReal (Real.exp (2*(k:ℝ)*(p:ℝ))) := by
  let ν := ginibreScaledWishartLaw (W:ℝ) W k
  let μ := Measure.pi (fun _ : J ↦ ν)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  let f (R : M[k]) := ENNReal.ofReal ((1+‖R‖)^p)
  have hf : Measurable f := (show Continuous (fun R : M[k] ↦ (1+‖R‖)^p) from
    (continuous_const.add continuous_norm).pow p).measurable.ennreal_ofReal
  have hNorm (R : J→M[k]) : ENNReal.ofReal ((1+‖R‖)^p)≤∑ i : J,f (R i) := by
    obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image (Finset.univ:Finset J) (fun i ↦ ‖R i‖) Finset.univ_nonempty
    have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (R i))).mpr (fun j ↦ hMax j (Finset.mem_univ _))
    have hPow : ENNReal.ofReal ((1+‖R‖)^p)≤f (R i) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (add_le_add_right h 1) p)
    exact hPow.trans (Finset.single_le_sum (f:=fun j ↦ f (R j)) (fun _ _ ↦ bot_le) hi)
  refine (lintegral_mono hNorm).trans ?_
  have hSum := lintegral_finsetSum (μ:=μ) (f:=fun i (R : J→M[k]) ↦ f (R i))
    Finset.univ (fun i _ ↦ hf.comp (measurable_pi_apply i))
  rw [hSum]
  have hEval (i : J) : (∫⁻ R : J→M[k],f (R i) ∂μ)=∫⁻ R,f R ∂ν :=
    (measurePreserving_eval (μ:=fun _ : J ↦ ν) i).lintegral_comp hf
  simp only [hEval,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul' le_rfl (lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le hk hkw p hp)

open scoped Matrix.Norms.L2Operator in
private def ginibreWishartTubeNorm (A : M[k]) : ℝ := ‖A‖

theorem measure_ginibreWishart_field_outside_tube_le
    {k l : ℕ} (W : ℕ) (hW : 0<W)
    {ε d : ℝ} (hε : 0<ε) (hε' : ε<1) (hd : 4*(k+1:ℝ)*ε≤d) :
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    μ (ginibreScalarWishartTube (k:=k) (l:=l) d)ᶜ≤((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
      (4*(k+1:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ))) := by
  intro μ
  let J := Fin (l+1)
  let M := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  let ν := ginibreScaledWishartLaw (W:ℝ) W (k+1)
  let B := (ginibreScalarWishartTube (k:=k) (l:=l) d)ᶜ
  let A : Set M := {R : M | 4*ε≤‖R-1‖}
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  have hA : MeasurableSet A := measurableSet_le measurable_const
    ((continuous_id.sub continuous_const : Continuous (fun R : M ↦ R-1)).norm.measurable)
  have hCover : B⊆⋃ i : J,(fun R : J→M ↦ R i) ⁻¹' A := by
    intro R hR
    simp only [B,Set.mem_compl_iff,ginibreScalarWishartTube,Set.mem_ofPred_eq] at hR
    push Not at hR
    obtain ⟨i,hi⟩ := hR
    change d<ginibreWishartTubeNorm (R i-1) at hi
    have hOp : ginibreWishartTubeNorm (R i-1) ≤ ((k+1:ℕ):ℝ)*‖R i-1‖ :=
      norm_ginibreL2Operator_le_card_mul_entry _ (norm_nonneg _)
        (fun a b ↦ Matrix.norm_entry_le_entrywise_sup_norm (R i-1))
    have h := (hd.trans hi.le).trans hOp
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change 4*ε≤‖R i-1‖
    apply le_of_mul_le_mul_left _ (show 0<(k+1:ℝ) by positivity)
    convert h using 1 <;> push_cast <;> ring
  have hMarginal (i : J) : μ ((fun R : J→M ↦ R i) ⁻¹' A)=ν A :=
    (measurePreserving_eval (μ:=fun _ : J ↦ ν) i).measure_preimage hA.nullMeasurableSet
  refine (measure_mono hCover).trans ((measure_iUnion_le _).trans ?_)
  simp only [hMarginal,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,J,Fintype.card_fin]
  exact mul_le_mul' le_rfl (by simpa only [Nat.cast_succ] using
    measure_ginibreWishart_matrix_far_le (k:=k+1) W hW hε hε')

set_option maxHeartbeats 4100000 in
theorem lintegral_ginibreWishart_field_outside_tube_pow_le
    {k l : ℕ} (W : ℕ) (hkw : k+1≤W) (p : ℕ) (hp : 4*p≤W)
    {ε d : ℝ} (hε : 0<ε) (hε' : ε<1) (hd : 4*(k+1:ℝ)*ε≤d) :
    let J := Fin (l+1)
    let M := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
    let ν := ginibreScaledWishartLaw (W:ℝ) W (k+1)
    let μ := Measure.pi (fun _ : J ↦ ν)
    (∫⁻ R : J→M in (ginibreScalarWishartTube (k:=k) (l:=l) d)ᶜ,
      ENNReal.ofReal ((1+‖R‖)^p) ∂μ)≤
      (((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (4*(k+1:ℝ)*(p:ℝ))))^(1/2:ℝ) *
      (((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
        (4*(k+1:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ))))^(1/2:ℝ) := by
  intro J M ν μ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let B := (ginibreScalarWishartTube (k:=k) (l:=l) d)ᶜ
  let f (R : J→M) := ENNReal.ofReal ((1+‖R‖)^p)
  let g := B.indicator (fun _ : J→M ↦ (1:ℝ≥0∞))
  have hB : MeasurableSet B := (measurableSet_ginibreScalarWishartTube _).compl
  have hf : Measurable f :=
    ((measurable_ginibreMatrixField_norm (I:=J) (k:=k+1)).const_add (1:ℝ)).pow_const p |>.ennreal_ofReal
  have hg : Measurable g := measurable_const.indicator hB
  have hEq (R : J→M) : B.indicator f R=f R*g R := by
    by_cases hR : R∈B <;> simp [g,hR]
  have hSq (R : J→M) : (g R)^2=g R := by
    by_cases hR : R∈B <;> simp [g,hR]
  have hPow (R : J→M) : (f R)^2=ENNReal.ofReal ((1+‖R‖)^(2*p)) := by
    unfold f
    rw [← ENNReal.ofReal_pow (by positivity),← pow_mul,Nat.mul_comm p]
  have hMass : μ B≤((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
      (4*(k+1:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ))) :=
    measure_ginibreWishart_field_outside_tube_le W (by omega) hε hε' hd
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h₂ hf.aemeasurable hg.aemeasurable
  have hH : (∫⁻ R,f R*g R ∂μ)≤(∫⁻ R,(f R)^2 ∂μ)^(1/2:ℝ)*(∫⁻ R,(g R)^2 ∂μ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
  change (∫⁻ R in B,f R ∂μ)≤_
  rw [← lintegral_indicator hB]
  simp_rw [hEq]
  refine hH.trans ?_
  simp_rw [hPow,hSq]
  unfold g
  rw [lintegral_indicator_const hB,one_mul]
  apply mul_le_mul'
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    have hMoment := lintegral_ginibreWishart_field_one_add_norm_pow_le
      (J:=J) W (Nat.succ_pos k) hkw (2*p) (by omega)
    have hExp : 2*((k+1:ℕ):ℝ)*((2*p:ℕ):ℝ)=4*(k+1:ℝ)*(p:ℝ) := by push_cast; ring
    simpa only [hExp,J,Fintype.card_fin] using hMoment
  · exact ENNReal.rpow_le_rpow hMass (by norm_num)

end NHBandPoisson
