module

public import NHBandPoisson.CrossoverCenterPhysicalPositiveMeanBound
public import NHBandPoisson.CrossoverCenterPositiveFrameMeanEnergy

/-! The positive coefficient of the actual triangular determinant
expansion has the critical Gaussian limit under the conditioned
quadratic frame law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

theorem measurable_crossoverCenterPhysicalPositiveCoefficient (k l : ℕ) (hl : 3≤l+1) :
    Measurable (crossoverCenterPhysicalPositiveCoefficient (k:=k) (l:=l)) := by
  have h (x : J[l]→X[k]) :=
    crossoverCenterPhysicalPositiveCoefficient_eq_mass_add_skewMean hl x
  simp only at h
  change Measurable (fun x : J[l]→X[k] ↦ crossoverCenterPhysicalPositiveCoefficient x)
  simp_rw [h]
  have hY : Continuous (fun x : J[l]→X[k] ↦ hermitianMatrixOfCoordinates ∘ x) :=
    continuous_pi fun i ↦ (continuous_hermitianMatrixOfCoordinates _).comp (continuous_apply i)
  have hM := ((crossoverCenterMassSkewLinear k).toContinuousLinearMap.continuous.comp
    continuous_crossoverCenterPositiveMassMean).comp hY
  have hTr : Continuous (fun T : M[k] ↦ T.trace) := by
    simp only [Matrix.trace,Matrix.diag_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i i
  exact (continuous_crossoverCenterHermitianPositiveLagCoefficient.comp hY).measurable.add
    (measurable_const.mul (hTr.comp (hM.pow 2)).measurable)

set_option maxHeartbeats 11500000 in
theorem exists_integral_norm_crossoverCenterPhysicalPositive_sub_Hermitian_le (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ l : ℕ, 2≤l → ∀ {W : ℝ}, 0<W →
      let ρ := crossoverHierarchicalFrameCoupling l 0 W (k+1)
      let F (z : Pair[l,k]) := crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)
      let G (z : Pair[l,k]) := crossoverCenterHermitianPositiveLagCoefficient
        (hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.1)
      Integrable (fun z ↦ ‖F z-G z‖) ρ ∧ (∫ z, ‖F z-G z‖ ∂ρ)≤C/W := by
  obtain ⟨A,hA,H⟩ := exists_integral_crossoverCenterClosedFrameMeanEnergy_le k
  obtain ⟨B,hB,J⟩ := exists_norm_crossoverCenterPhysicalPositiveCoefficient_sub_mass_le k
  refine ⟨B*A,by positivity,?_⟩
  intro l hl W hW ρ F G
  let Y (z : Pair[l,k]) := hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.1
  let E (z : Pair[l,k]) := ((l+1:ℕ):ℝ)*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean (Y z))
  have hE : Integrable E ρ ∧ (∫ z,E z ∂ρ)≤A/W := H l (by omega) hW
  have hF : Measurable F := (measurable_crossoverCenterPhysicalPositiveCoefficient k l (by omega)).comp
    (measurable_ginibreFrameCloseCoordinates.comp measurable_fst)
  have hG : Measurable G := continuous_crossoverCenterHermitianPositiveLagCoefficient.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (continuous_hermitianMatrixOfCoordinates _).measurable.comp
      (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst))
  have hP (z : Pair[l,k]) : ‖F z-G z‖≤B*E z := J l (by omega) (ginibreFrameCloseCoordinates z.1)
  have hI : Integrable (fun z ↦ ‖F z-G z‖) ρ :=
    (hE.1.const_mul B).mono' (hF.sub hG).norm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hP z)
  refine ⟨hI,(integral_mono hI (hE.1.const_mul B) hP).trans ?_⟩
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hE.2 hB.le

set_option maxHeartbeats 10000000 in
theorem tendsto_integral_norm_crossoverCenterPhysicalPositiveFrameBridge_withIntegrability
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    Tendsto (fun n ↦ ∫ z : Pair[l n,k], ‖
      crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)-
      ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖ ∂ρ n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Integrable (fun z : Pair[l n,k] ↦ ‖
      crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)-
      ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖) (ρ n) := by
  intro ρ
  let c : ℂ := ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)
  let A (n : ℕ) (z : Pair[l n,k]) :=
    crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)
  let B (n : ℕ) (z : Pair[l n,k]) := crossoverCenterHermitianPositiveLagCoefficient
    (hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.1)
  let F (n : ℕ) (z : Pair[l n,k]) := if 2≤l n then A n z else B n z
  have hF (n : ℕ) : Measurable (F n) := by
    by_cases hn : 2≤l n
    · simp only [F,hn,ite_true,A]
      exact (measurable_crossoverCenterPhysicalPositiveCoefficient k (l n) (by omega)).comp
        (measurable_ginibreFrameCloseCoordinates.comp measurable_fst)
    · simp only [F,hn,ite_false,B]
      exact continuous_crossoverCenterHermitianPositiveLagCoefficient.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (continuous_hermitianMatrixOfCoordinates _).measurable.comp
          (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst))
  obtain ⟨C,hC,H⟩ := exists_integral_norm_crossoverCenterPhysicalPositive_sub_Hermitian_le k
  have hD : ∀ᶠ n in atTop, Integrable (fun z ↦ ‖F n z-B n z‖) (ρ n) ∧
      (∫ z, ‖F n z-B n z‖ ∂ρ n)≤C/W n := by
    filter_upwards [hl.eventually_ge_atTop 2,hW.eventually_gt_atTop 0] with n hn hWn
    simpa only [F,hn,ite_true,A,B] using H (l n) hn hWn
  have hD₀ : Tendsto (fun n ↦ ∫ z, ‖F n z-B n z‖ ∂ρ n) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
      (hD.mono fun _ hn ↦ hn.2) (by simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp hW).const_mul C)
  have hI : ∀ᶠ n in atTop, Integrable (fun z ↦ ‖B n z-c‖) (ρ n) := by
    filter_upwards [hl.eventually_ge_atTop 2,hW.eventually_gt_atTop 0] with n hn hWn
    let hK := (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1)
      le_rfl zero_lt_one (by norm_num) hWn (l n)).1
    let _ : IsProbabilityMeasure (ρ n) :=
      isProbabilityMeasure_crossoverHierarchicalFrameCoupling (l n) 0 (W n) hK (k+1)
    have hM := exists_crossoverSourcePositiveCoupling_energy (k+1) (δ:=1) zero_lt_one le_rfl
    obtain ⟨C,hC,D,hD,H⟩ := hM
    let Y (z : Pair[l n,k]) (i : J[l n]) :=
      hermitianMatrixOfCoordinates (ginibreFrameCloseCoordinates z.1 i)
    let S (z : Pair[l n,k]) (i : J[l n]) := Real.sqrt (W n) • Y z i
    have hSy (z : Pair[l n,k]) (i : J[l n]) :
        S z i=hermitianMatrixOfCoordinates (Real.sqrt (W n) • ginibreFrameCloseCoordinates z.1 i) :=
      ((hermitianMatrixOfCoordinatesLinear (k+1)).map_smul _ _).symm
    have hE (i : J[l n]) : Integrable (fun z ↦ ‖S z i‖^2) (ρ n) := by
      simpa only [hSy] using ((H (by omega : 1≤l n) le_rfl (by norm_num) hWn).2 i).1
    have hN (i : J[l n]) : Integrable (fun z ↦ ‖Y z i‖^2) (ρ n) := by
      have h (z : Pair[l n,k]) : ‖Y z i‖^2=(W n)⁻¹*‖S z i‖^2 := by
        simp only [S,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hWn.le]
        field_simp
      simp only [h]
      exact (hE i).const_mul _
    have hMeas (i : J[l n]) : Measurable (fun z ↦ Y z i) :=
      (continuous_hermitianMatrixOfCoordinates _).measurable.comp
        (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst)
    have hPair (i j : J[l n]) : Integrable (fun z ↦ Y z i*Y z j) (ρ n) :=
      ((hN i).add (hN j)).div_const 2 |>.mono' ((hMeas i).mul (hMeas j)).aestronglyMeasurable
        (.of_forall fun z ↦ (norm_mul_le _ _).trans (by
          change _≤(‖Y z i‖^2+‖Y z j‖^2)/2
          nlinarith [sq_nonneg (‖Y z i‖-‖Y z j‖)]))
    let hTr : M[k] →L[ℂ] ℂ := Matrix.traceLinearMap (Fin (k+1)) ℂ ℂ |>.toContinuousLinearMap
    have hBI : Integrable (B n) (ρ n) := by
      unfold B crossoverCenterHermitianPositiveLagCoefficient
      exact (integrable_finsetSum _ fun j _ ↦ (integrable_finsetSum _ fun i _ ↦
        hTr.integrable_comp (hPair i (i+j))).const_mul _).const_mul _
    exact (hBI.sub (integrable_const c)).norm
  have hT := tendsto_integral_norm_of_integral_norm_sub ρ F B c hF (hD.mono fun _ hn ↦ hn.1) hI hD₀
    (tendsto_integral_norm_crossoverCenterPositiveHermitianFrameBridge k l hl W hW hAspect)
  constructor
  · refine hT.congr' ((hl.eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    simp only [F,hn,ite_true,A,c]
  · filter_upwards [hD,hI,hl.eventually_ge_atTop 2] with n hDn hIn hn
    have hf : Integrable (fun z ↦ ‖F n z-c‖) (ρ n) := (hDn.1.add hIn).mono'
      ((hF n).sub_const c).norm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc
          ‖F n z-c‖ = ‖(F n z-B n z)+(B n z-c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _)
    simpa only [F,hn,ite_true,A,c] using hf

theorem tendsto_integral_norm_crossoverCenterPhysicalPositiveFrameBridge
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    Tendsto (fun n ↦ ∫ z : Pair[l n,k], ‖
      crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)-
      ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖ ∂ρ n) atTop (𝓝 0) :=
  (tendsto_integral_norm_crossoverCenterPhysicalPositiveFrameBridge_withIntegrability k l hl W hW hAspect).1

theorem tendsto_measureReal_crossoverCenterPhysicalPositiveFrameBridge_norm_gt
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) {ε : ℝ} (hε : 0<ε) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    Tendsto (fun n ↦ (ρ n).real {z : Pair[l n,k] | ε<‖
      crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)-
      ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖}) atTop (𝓝 0) := by
  intro ρ
  obtain ⟨hLim,hInt⟩ := tendsto_integral_norm_crossoverCenterPhysicalPositiveFrameBridge_withIntegrability
    k l hl W hW hAspect
  let c : ℂ := ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)
  let f n (z : Pair[l n,k]) := ‖crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)-c‖
  have hb : Tendsto (fun n ↦ (∫ z,f n z ∂ρ n)/ε) atTop (𝓝 0) := by
    simpa only [zero_div] using hLim.div_const ε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hb
  filter_upwards [hInt,hW.eventually_gt_atTop 0] with n hn hWn
  let _ : IsProbabilityMeasure (ρ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling (l n) 0 (W n)
    (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) hWn (l n)).1 (k+1)
  have hMark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (ρ n) fun z ↦ norm_nonneg (crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)-c))
      (show Integrable (f n) (ρ n) from hn) ε
  refine (measureReal_mono (s₂:={z | ε≤f n z}) (fun z hz ↦ (show ε<f n z from hz).le)).trans ?_
  apply (le_div_iff₀ hε).mpr
  rw [mul_comm]
  exact hMark

end NHBandPoisson
