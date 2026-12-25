module

public import NHBandPoisson.CrossoverArcMarkedBorderProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Linearity of the output column and the conditional L² triangle
inequality give mixed bounds for sums of spatial marks. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "I" => Site (1+k) (l+1)
local notation "J" => Fin (l+1)

variable (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1)) (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

theorem crossoverArcSpatialBorderSquaredMoment_root_eq_eLpNorm
    (γ : ℝ≥0) (a z c : R→ℂ) (u : U) :
    (crossoverArcSpatialBorderSquaredMoment d q γ a z u c)^(1/2:ℝ)=
      eLpNorm (crossoverRankOneSpatialBorder d q a z u c) 2 (schurFlagRegressionSampleLaw S q γ) := by
  rw [← lintegral_crossoverRankOneSpatialBorder_norm_sq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    (measurable_crossoverRankOneSpatialBorder_fixedFrame d q a z u c).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.rpow_natCast]
  rfl

theorem crossoverArcSpatialBorderSquaredMoment_root_sum_smul_le
    {E : Type*} [Fintype E] (γ : ℝ≥0) (a z : R→ℂ) (u : U)
    (α : E→ℂ) (c : E→R→ℂ) :
    (crossoverArcSpatialBorderSquaredMoment d q γ a z u (∑ j,α j • c j))^(1/2:ℝ)≤
      ∑ j,‖α j‖ₑ*(crossoverArcSpatialBorderSquaredMoment d q γ a z u (c j))^(1/2:ℝ) := by
  classical
  let B (c : R→ℂ) := crossoverRankOneSpatialBorder d q a z u c
  let μ := schurFlagRegressionSampleLaw S q γ
  have hPoint : B (∑ j,α j • c j)=∑ j,α j • B (c j) := by
    funext x
    rw [Finset.sum_apply]
    let M := (crossoverRankOneSpatialRegressedMatrix d q a u x - Matrix.diagonal z)*u.val
    let N (v : R→ℂ) := (M.updateCol (Sum.inl 0) v).det
    change N (∑ j,α j • c j)=∑ j,α j* N (c j)
    have hN : ∀ K : Finset E,N (∑ j∈K,α j • c j)=∑ j∈K,α j*N (c j) := by
      intro K
      induction K using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty,N]
        exact Matrix.det_eq_zero_of_column_eq_zero (Sum.inl 0) (fun i ↦
          by rw [Matrix.updateCol_self,Pi.zero_apply])
      | insert i K hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        change (M.updateCol (Sum.inl 0) (α i • c i+∑ j∈K,α j • c j)).det=_
        rw [Matrix.det_updateCol_add,Matrix.det_updateCol_smul]
        change α i*N (c i)+N (∑ j∈K,α j • c j)=_
        rw [ih]
    exact hN Finset.univ
  simp_rw [crossoverArcSpatialBorderSquaredMoment_root_eq_eLpNorm]
  change eLpNorm (B (∑ j,α j • c j)) 2 μ≤∑ j,‖α j‖ₑ*eLpNorm (B (c j)) 2 μ
  rw [hPoint]
  simpa only [eLpNorm_const_smul] using
    (eLpNorm_sum_le (f:=fun j ↦ α j • B (c j)) (s:=Finset.univ) (μ:=μ) (p:=2) (by norm_num))

set_option maxHeartbeats 2400000 in
theorem crossoverArcSpatialBorderMomentEnvelope_le_integral_marked_sum
    {E : Type*} [Fintype E] (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    {ε : ℂ} (hε : ε≠0) (δ : ℂ→J→ℂ) (f : J→ℂ) (g : E→J→ℂ)
    (α : ℂ→E→ℂ) (ω : ℂ→ℝ≥0∞) :
    crossoverArcSpatialBorderMomentEnvelope h hm ε (fun z i ↦ δ z i.1)
      (fun _ i ↦ f i.1) (fun z i ↦ ∑ j,α z j*g j i.1) ω≤
      ∫⁻ z : ℂ,ω z*∑ j,‖α z j‖ₑ*
        crossoverArcSpatialMarkedBorderProduct h hm ε (fun i ↦ ε*z-δ z i) f (g j) := by
  let d := schurFlagRingLayout h hm
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let μ : Measure U := complexUnitaryHaar R
  let β (z : ℂ) (i : J) := ε*z-δ z i
  let a (z : ℂ) (i : R) := β z (d i).1
  let D z (u : U) := crossoverArcSchurSpatialPinDensity d q γ (a z) u
  let V z (g : J→ℂ) (u : U) :=
    crossoverArcSpatialBorderSquaredMoment d q γ (a z) (a z) u (crossoverArcWeightedPinColumn d g u)
  let c := ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)
  have hV (z : ℂ) (g : J→ℂ) : Measurable (V z g) := by
    apply measurable_crossoverArcSpatialBorderSquaredMoment_family d q γ measurable_const measurable_const
      _ measurable_id
    refine Measurable.of_eval fun i ↦ ?_
    exact (measurable_subtype_coe.eval_matrix (i:=i) (j:=Sum.inl 0)).const_mul _
  have hD (z : ℂ) : Measurable (D z) :=
    measurable_crossoverArcSchurSpatialPinDensity_family d q γ measurable_const measurable_id
  have hSum (z : ℂ) (u : U) :
      V z (fun i ↦ ∑ j,α z j*g j i) u^(1/2:ℝ)≤∑ j,‖α z j‖ₑ*(V z (g j) u)^(1/2:ℝ) := by
    have hCol : crossoverArcWeightedPinColumn d (fun i ↦ ∑ j,α z j*g j i) u=
        ∑ j,α z j • crossoverArcWeightedPinColumn d (g j) u := by
      funext i
      simp only [crossoverArcWeightedPinColumn,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    unfold V
    rw [hCol]
    exact crossoverArcSpatialBorderSquaredMoment_root_sum_smul_le d q γ (a z) (a z) u (α z) _
  have hScale (z : ℂ) : (ε*z)/ε=z := by rw [mul_comm,mul_div_cancel_right₀ _ hε]
  let F (e : ℂ) :=
    let b (i : R) := e-δ (e/ε) (d i).1
    let P (u : U) := crossoverArcSchurSpatialPinDensity d q γ b u
    let M (g : J→ℂ) (u : U) :=
      crossoverArcSpatialBorderSquaredMoment d q γ b b u (crossoverArcWeightedPinColumn d g u)
    ∫⁻ u : U,P u*(ω (e/ε)*(M f u^(1/2:ℝ)*M (fun i ↦ ∑ j,α (e/ε) j*g j i) u^(1/2:ℝ))) ∂μ
  change ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*(∫⁻ e,F e)≤_
  rw [lintegral_complex_mul_left_scaling ε hε F,← mul_assoc,
    mul_comm (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1))]
  simp only [F,hScale]
  change c*(∫⁻ z : ℂ,∫⁻ u : U,D z u*(ω z*(V z f u^(1/2:ℝ)*
    V z (fun i ↦ ∑ j,α z j*g j i) u^(1/2:ℝ))) ∂μ)≤_
  have hBound (z : ℂ) :
      c*(∫⁻ u : U,D z u*(ω z*(V z f u^(1/2:ℝ)*
        V z (fun i ↦ ∑ j,α z j*g j i) u^(1/2:ℝ))) ∂μ)≤
        ω z*∑ j,‖α z j‖ₑ*crossoverArcSpatialMarkedBorderProduct h hm ε (β z) f (g j) := by
    apply mul_le_mul' le_rfl (lintegral_mono
      (fun u ↦ mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hSum z u))))) |>.trans_eq
    have hExpand (u : U) : D z u*(ω z*(V z f u^(1/2:ℝ)*∑ j,‖α z j‖ₑ*(V z (g j) u)^(1/2:ℝ)))=
        ∑ j,(ω z*‖α z j‖ₑ)*(D z u*(V z f u^(1/2:ℝ)*V z (g j) u^(1/2:ℝ))) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ac_rfl)
    have hBase (j : E) : Measurable (fun u ↦ D z u*(V z f u^(1/2:ℝ)*V z (g j) u^(1/2:ℝ))) :=
      (hD z).mul (((hV z f).pow_const _).mul ((hV z (g j)).pow_const _))
    have hTerm (j : E) : Measurable (fun u ↦
        (ω z*‖α z j‖ₑ)*(D z u*(V z f u^(1/2:ℝ)*V z (g j) u^(1/2:ℝ)))) :=
      measurable_const.mul (hBase j)
    simp_rw [hExpand]
    rw [lintegral_finsetSum _ (fun j _ ↦ hTerm j),Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_const_mul _ (hBase j)]
    change c*((ω z*‖α z j‖ₑ)*(∫⁻ u,D z u*(V z f u^(1/2:ℝ)*V z (g j) u^(1/2:ℝ)) ∂μ))=
      ω z*(‖α z j‖ₑ*(c*(∫⁻ u,D z u*(V z f u^(1/2:ℝ)*V z (g j) u^(1/2:ℝ)) ∂μ)))
    ac_rfl
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact lintegral_mono hBound

end NHBandPoisson
