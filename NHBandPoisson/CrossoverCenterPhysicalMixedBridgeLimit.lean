module

public import NHBandPoisson.CrossoverCenterMixedUnrestrictedFrame

/-! The entire mixed center determinant coefficient vanishes under
the conditioned positive law and an independent compact trace field. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "P[" k "]" => (Fin (k+1)×Fin (k+1))
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])
local notation "Grid[" l "," k "]" => J[l]×P[k]→ℝ
local notation "μ[" l "," k "]" => Measure.pi (fun _ : J[l]×P[k] ↦ gaussianReal 0 1)

set_option maxHeartbeats 15500000 in
theorem tendsto_measureReal_crossoverCenterMixedMassFrameBridge_norm_gt
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (y : ∀ n,Ω n→J[l n]→ℝ) (hy : ∀ n,Measurable (y n)) {B : ℝ} (hB : 0≤B)
    (hEnergy : ∀ᶠ n in atTop, Integrable (fun ω ↦ ∑ i,(y n ω i)^2) (ν n) ∧
      (∫ ω,∑ i,(y n ω i)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    Tendsto (fun n ↦ ((ν n).prod (ρ n)).real
      {z : Ω n×Pair[l n,k] | ε<‖crossoverCenterMixedMassLag
        (hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.2.1) (y n z.1)‖}) atTop (𝓝 0) := by
  intro ρ
  let μ n := (ν n).prod (ρ n)
  let X (n : ℕ) (z : Pair[l n,k]) := hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.1
  let Y (n : ℕ) (z : Pair[l n,k]) := hermitianMatrixOfCoordinates ∘ z.2
  let F (n : ℕ) (z : Ω n×Pair[l n,k]) := crossoverCenterMixedMassLag (X n z.2) (y n z.1)
  let G (n : ℕ) (z : Ω n×Pair[l n,k]) := crossoverCenterMixedMassLag (Y n z.2) (y n z.1)
  let s n := Real.sqrt (W n)
  let T n := crossoverSourceFilteredHermitian (k:=k+1) (L:=l n+1) (Finset.range (l n+1))
    (crossoverScalarARWeight 0 (l n+1))
  have hG₀ : Tendsto (fun n ↦ (μ n).real {z | ε/2<‖G n z‖}) atTop (𝓝 0) := by
    apply (tendsto_measureReal_crossoverCenterMixedUnrestrictedGrid_norm_gt ν k l hl W hW
      y hy hEnergy (half_pos hε)).congr'
    filter_upwards [hl.eventually_ge_atTop 1,hW.eventually_gt_atTop 0] with n hn hWn
    let _ : IsProbabilityMeasure (ρ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling
      (l n) 0 (W n)
      (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) hWn (l n)).1
      (k+1)
    let R (z : Pair[l n,k]) (i : J[l n]) := hermitianMatrixOfCoordinates (s n • z.2 i)
    let V (z : Ω n×(J[l n]→M[k])) := (((s n)⁻¹:ℝ):ℂ)*crossoverCenterMixedMassLag z.2 (y n z.1)
    let A : Set (Ω n×(J[l n]→M[k])) := {z | ε/2<‖V z‖}
    have hR : Measurable R := measurable_pi_iff.mpr fun i ↦
      (continuous_hermitianMatrixOfCoordinates _).measurable.comp
        (((measurable_pi_apply i).comp measurable_snd).const_smul (s n))
    have hT : Measurable (T n) := measurable_pi_iff.mpr fun i ↦
      (continuous_crossoverSourceFilteredHermitian _ _ i).measurable
    let H : Ω n×(J[l n]→M[k])→(J[l n]→M[k])×(J[l n]→ℝ) := fun z ↦ (z.2,y n z.1)
    have hH : Measurable H := measurable_snd.prodMk ((hy n).comp measurable_fst)
    have hV : Measurable V :=
      (continuous_crossoverCenterMixedMassLag.measurable.comp hH).const_mul _
    have hA : MeasurableSet A := measurableSet_lt measurable_const hV.norm
    have hRmap : (ρ n).map R=(μ[l n,k]).map (T n) :=
      map_crossoverSource_standardizedUnrestrictedFrame_eq_FrobeniusFilter (k:=k) (q:=0) (δ:=1)
        le_rfl zero_lt_one le_rfl (by norm_num) hWn (by omega)
    have hMap : ((ν n).prod μ[l n,k]).map (Prod.map id (T n))=
        (μ n).map (Prod.map id R) := by
      change ((ν n).prod μ[l n,k]).map (Prod.map id (T n))=
        ((ν n).prod (ρ n)).map (Prod.map id R)
      rw [← Measure.map_prod_map (ν n) μ[l n,k] measurable_id hT,
        ← Measure.map_prod_map (ν n) (ρ n) measurable_id hR,hRmap]
    have hLeft : (Prod.map id (T n)) ⁻¹' A=
        {z : Ω n×Grid[l n,k] | ε/2<
          ‖((Real.sqrt (W n))⁻¹:ℝ)*crossoverCenterMixedMassLag (T n z.2) (y n z.1)‖} := rfl
    have hRight : (Prod.map id R) ⁻¹' A={z : Ω n×Pair[l n,k] | ε/2<‖G n z‖} := by
      ext z
      have hS (i : J[l n]) : R z.2 i=s n • Y n z.2 i :=
        (hermitianMatrixOfCoordinatesLinear (k+1)).map_smul _ _
      have hs : (s n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hWn).ne'
      change ε/2<‖(((s n)⁻¹:ℝ):ℂ)*crossoverCenterMixedMassLag (R z.2) (y n z.1)‖ ↔ ε/2<‖G n z‖
      rw [show R z.2=(fun i ↦ s n • Y n z.2 i) from funext hS,crossoverCenterMixedMassLag_smul,
        Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ hs,one_mul]
    change ((ν n).prod μ[l n,k]).real _=(μ n).real _
    rw [← hLeft,← hRight,Measure.real,Measure.real,← Measure.map_apply (measurable_id.prodMap hT) hA,
      ← Measure.map_apply (measurable_id.prodMap hR) hA,hMap]
  obtain ⟨C,hC,H⟩ := exists_integral_norm_crossoverCenterMixedFrameCoupling_le k
  have hD : ∀ᶠ n in atTop, Integrable (fun z ↦ ‖F n z-G n z‖) (μ n) ∧
      (∫ z,‖F n z-G n z‖ ∂μ n)≤C*(1+B)/s n := by
    filter_upwards [hl.eventually_ge_atTop 2,hW.eventually_gt_atTop 0,hEnergy] with n hn hWn hEn
    exact H (l n) hn hWn (ν n) (y n) (hy n) hB hEn.1 hEn.2
  have hD₀ : Tendsto (fun n ↦ (μ n).real {z | ε/2<‖F n z-G n z‖}) atTop (𝓝 0) := by
    have hRate : Tendsto (fun n ↦ (2*C*(1+B)/ε)/s n) atTop (𝓝 0) := by
      simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW)).const_mul (2*C*(1+B)/ε)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hRate
    filter_upwards [hD,hW.eventually_gt_atTop 0] with n hDn hWn
    let hK := (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1)
      le_rfl zero_lt_one (by norm_num) hWn (l n)).1
    let _ : IsProbabilityMeasure (ρ n) :=
      isProbabilityMeasure_crossoverHierarchicalFrameCoupling (l n) 0 (W n) hK (k+1)
    let _ : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
    have hMark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all (μ n) fun z ↦ norm_nonneg (F n z-G n z)) hDn.1 (ε/2)
    refine (measureReal_mono (μ:=μ n) (fun z hz ↦ (show ε/2<‖F n z-G n z‖ from hz).le)).trans ?_
    apply le_of_mul_le_mul_left _ (half_pos hε)
    refine (hMark.trans hDn.2).trans_eq ?_
    field_simp
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa using hD₀.add hG₀)
  filter_upwards [hW.eventually_gt_atTop 0] with n hWn
  let hK := (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1)
    le_rfl zero_lt_one (by norm_num) hWn (l n)).1
  let _ : IsProbabilityMeasure (ρ n) :=
    isProbabilityMeasure_crossoverHierarchicalFrameCoupling (l n) 0 (W n) hK (k+1)
  let _ : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
  change (μ n).real {z | ε<‖F n z‖}≤_
  refine (measureReal_mono (s₂:={z | ε/2<‖F n z-G n z‖}∪{z | ε/2<‖G n z‖}) ?_).trans
    (measureReal_union_le _ _)
  intro z hz
  by_contra! h
  have h₁ : ‖F n z-G n z‖≤ε/2 := le_of_not_gt fun ha ↦ h (Or.inl ha)
  have h₂ : ‖G n z‖≤ε/2 := le_of_not_gt fun ha ↦ h (Or.inr ha)
  have h := (norm_add_le (F n z-G n z) (G n z)).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel,add_halves] at h
  exact (show ε<‖F n z‖ from hz).not_ge h

set_option maxHeartbeats 5000000 in
theorem tendsto_measureReal_crossoverCenterPhysicalMixedFrameBridge_norm_gt
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (Y : ∀ n,Ω n→J[l n]→M[k]) (hY : ∀ n,Measurable (Y n))
    (hHerm : ∀ n ω i,(Y n ω i).IsHermitian) {B : ℝ} (hB : 0≤B)
    (hEnergy : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ∑ i,((Y n ω i).trace.re)^2) (ν n) ∧
      (∫ ω,∑ i,((Y n ω i).trace.re)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    Tendsto (fun n ↦ ((ν n).prod (ρ n)).real
      {z : Ω n×Pair[l n,k] | ε<‖crossoverCenterPhysicalMixedTraceLog
        (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)‖}) atTop (𝓝 0) := by
  intro ρ
  let y n (ω : Ω n) (i : J[l n]) := (Y n ω i).trace.re
  have hy (n : ℕ) : Measurable (y n) := measurable_pi_iff.mpr fun i ↦
    (Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp ((measurable_pi_apply i).comp (hY n))
  have hTr (n : ℕ) (ω : Ω n) (i : J[l n]) : (Y n ω i).trace=(y n ω i:ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im,ginibreHermitian_trace_im_eq_zero _ (hHerm n ω i)]
  refine (tendsto_measureReal_crossoverCenterMixedMassFrameBridge_norm_gt ν k l hl W hW
    y hy hB hEnergy hε).congr fun n ↦ ?_
  congr 1
  ext z
  change ε<‖crossoverCenterMixedMassLag _ _‖ ↔ ε<‖crossoverCenterPhysicalMixedTraceLog _ _‖
  rw [crossoverCenterPhysicalMixedTraceLog_eq_mixedMassLag _ _ _ (hTr n z.1),
    norm_mul,norm_neg,Complex.norm_I,one_mul]

end NHBandPoisson
