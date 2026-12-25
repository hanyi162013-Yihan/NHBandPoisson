module

public import NHBandPoisson.CrossoverArcSpatialBorderCompression
public import NHBandPoisson.CrossoverArcSchurFixedFrame
public import NHBandPoisson.SchurFlagRingDuality

/-! Finite Gaussian duality for spatial pins and a separate weighted
output column, with the exact row-dependent mean. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal BigOperators ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "J" => Fin (l+1)
local notation "U" => ComplexUnitary R
local notation "K" => Matrix (Fin m) (Fin m) ℂ

private theorem crossoverArcMixedNoise_eq_sum
    (L : J→Matrix (Fin m) R ℂ) (H : J→Matrix R (Fin m) ℂ)
    (g : J × (R × R)→ℂ) :
    ginibreDualitySpatialNoise (fun i r ↦ (L i).col r)
      (fun i r a ↦ conj (H i r a)) g=
      ∑ i : J,L i*(Matrix.of (fun r s ↦ g (i,(r,s))))*H i := by
  ext a b
  simp only [ginibreDualitySpatialNoise,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,Matrix.col_apply,Complex.conj_conj,Matrix.mul_apply,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

set_option maxHeartbeats 5700000 in
theorem integral_crossoverRankOneSpatialBorder_sq_eq_mixedDuality
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : R→ℂ) (u v : U) (r : ℂ)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) i).det≠0) :
    let S := schurFlagReindexedRingSupport d
    let W := (1+k:ℕ)
    let Q := schurFlagUnitaryColumns u
    let L := schurFlagComplementColumns v
    let H := schurFlagComplementColumns u
    let D := Lᴴ*(Matrix.diagonal a*crossoverRankOneRegressedMatrix d q 1 u 0-Matrix.diagonal z)*H
    let P := schurFlagRingNormalizedProjection d
    let E (i : J) := Lᴴ*schurFlagBlockProjection (fun s ↦ (d s).1) i*L
    let C (i : J) := flagComplementCovariance (P i) Q H
    (∫ x : SchurFlagSplitRows S q,
      ((‖crossoverRankOneSpatialBorder d q a z u (r • v.val.col (Sum.inl 0)) x‖^2:ℝ):ℂ)
      ∂schurFlagRegressionSampleLaw S q (6*(W:ℝ≥0))⁻¹)=
      ((‖r‖^2:ℝ):ℂ)*
        ∫ ξ : J × (Fin 1 × Fin 1)→ℂ,(ginibreDualityFlavorCovarianceMatrix D (fun _ ↦ 0) E C ξ).det
          ∂Measure.pi (fun _ : J × (Fin 1 × Fin 1) ↦ circularGaussian (2*(W:ℝ≥0))⁻¹) := by
  intro S W Q L H D P E C
  let Y := SchurFlagSplitRows S q
  let b (i : R) := (d i).1
  let P₀ := schurFlagRingActiveProjection d
  let c := (Real.sqrt 3)⁻¹
  let σ : ℝ≥0 := (2*(W:ℝ≥0))⁻¹
  let τ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let U₀ := schurFlagLeftNoiseChannel b L
  let V₀ := schurFlagRightNoiseChannel P₀ Q H c
  let T (g : J × (R × R)→ℂ) := schurFlagSplitAmbientNoise S q (schurFlagBandGaussianArray b c g)
  have hc : c^2=1/3 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hσ : (show ℝ≥0 from ⟨c^2,sq_nonneg c⟩)*σ=τ := by
    apply NNReal.eq
    change c^2*((2:ℝ)*(W:ℝ))⁻¹=((6:ℝ)*(W:ℝ))⁻¹
    have hW : (W:ℝ)≠0 := by unfold W; positivity
    rw [hc]
    field_simp [hW]
    norm_num
  have hGauss := measurePreserving_schurFlagSplitBandGaussian S q b c σ
  rw [hσ] at hGauss
  have hP₀ (i : R) : schurFlagRowSupportProjection S i=P₀ (b i) := by
    change schurFlagRowSupportProjection S i=schurFlagRingActiveProjection d (b i)
    rw [schurFlagRingActiveProjection_diagonal]
    rfl
  have hG (i : J) : (flagConstraintCovariance (P₀ i) Q).PosDef :=
    schurFlagRingRawBlockCovariance_posDef d q (by omega : 0<W) Q hu i
  have hSplit (g : J × (R × R)→ℂ) :
      Lᴴ*(crossoverRankOneSpatialRegressedMatrix d q a u (T g)-Matrix.diagonal z)*H=
        D+ginibreDualitySpatialNoise U₀ V₀ g := by
    let X := crossoverRankOneRegressedMatrix d q 1 u 0
    have hB : schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ (0:ℂ)) 0=0 := by
      ext i j
      have hi : i=0 := Subsingleton.elim _ _
      have hj : j=0 := Subsingleton.elim _ _
      subst i j
      simp
    have hCenter : crossoverRankOneRegressedMatrix d q 0 u (T g)=
        ∑ i : J,schurFlagBlockProjection b i*
          (Matrix.of (fun r s ↦ (c:ℂ)*g (i,(r,s))) * flagRowResidualCovariance (P₀ i) Q) := by
      unfold crossoverRankOneRegressedMatrix T
      rw [schurFlagSplitRowsMatrix_intrinsicRegression_block S q b P₀ hP₀ Q _ c g,hB]
      simp [schurFlagBlockRegressionMean]
    rw [crossoverRankOneSpatialRegressedMatrix_eq_center_add_mean,hCenter,add_sub_assoc]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul]
    rw [add_comm]
    congr 1
    have hN : ginibreDualitySpatialNoise U₀ V₀ g=
        ∑ i : J,(Lᴴ*schurFlagBlockProjection b i)*(Matrix.of (fun r s ↦ g (i,(r,s))))*
          ((c:ℂ) • (flagRowResidualCovariance (P₀ i) Q * H)) :=
      crossoverArcMixedNoise_eq_sum _ _ g
    rw [hN]
    apply Finset.sum_congr rfl
    intro i _
    have hh : Matrix.of (fun r s ↦ (c:ℂ)*g (i,(r,s))) =
      (c:ℂ) • Matrix.of (fun r s ↦ g (i,(r,s))) := rfl
    rw [hh]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  let F (x : Y) := ((‖(Lᴴ*(crossoverRankOneSpatialRegressedMatrix d q a u x-Matrix.diagonal z)*H).det‖^2:ℝ):ℂ)
  have hF : Measurable F := by
    have hX := measurable_crossoverRankOneSpatialRegressedMatrix_fixedFrame d q a u
    have hT : Continuous (fun X : Matrix R R ℂ ↦ Lᴴ*(X-Matrix.diagonal z)*H) :=
      (continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const
    exact Complex.continuous_ofReal.measurable.comp ((hT.matrix_det.norm.pow 2).measurable.comp hX)
  have hEq (x : Y) : ((‖crossoverRankOneSpatialBorder d q a z u (r • v.val.col (Sum.inl 0)) x‖^2:ℝ):ℂ)=
      ((‖r‖^2:ℝ):ℂ)*F x := by
    unfold crossoverRankOneSpatialBorder F
    rw [← Complex.ofReal_mul,norm_sq_crossoverArcBorder_eq_mixedCompression]
  simp_rw [hEq]
  rw [integral_const_mul]
  apply congrArg (fun h : ℂ ↦ ((‖r‖^2:ℝ):ℂ)*h)
  rw [← hGauss.map_eq,integral_map hGauss.measurable.aemeasurable hF.aestronglyMeasurable]
  change (∫ g : J × (R × R)→ℂ,F (T g) ∂Measure.pi (fun _ : J × (R × R) ↦ circularGaussian σ))=_
  have hFn (g : J × (R × R)→ℂ) : F (T g)=
      ((‖(D+ginibreDualitySpatialNoise U₀ V₀ g).det‖^2:ℝ):ℂ) := by
    unfold F
    rw [hSplit]
  simp only [hFn]
  have hDet := integral_ginibreFiniteGaussianDuality D (fun _ : Fin 1 ↦ (0:ℂ))
    (fun _ : J ↦ σ) U₀ V₀
  simp only [Fin.prod_univ_one,zero_smul,sub_zero] at hDet
  refine hDet.trans ?_
  have hE := ginibreDualityGram_schurFlagLeftNoiseChannel b L
  have hC (i : J) := ginibreDualityGram_schurFlagRightNoiseChannel P₀ Q H i c
    (show c*c=1/3 by rw [← pow_two]; exact hc)
    (schurFlagRingActiveProjection_posSemidef d i) (schurFlagRingActiveProjection_mul_self d i) (hG i)
  apply integral_congr_ae
  filter_upwards with ξ
  unfold ginibreDualityFlavorMatrix
  simp only [U₀,V₀,hE,hC]
  rfl

end NHBandPoisson
