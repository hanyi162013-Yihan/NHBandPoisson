module

public import NHBandPoisson.QuadraticRingIncrementDensity
public import NHBandPoisson.QuadraticRingInterpolatedTightness
public import NHBandPoisson.GibbsConcentration
public import Mathlib.Probability.Moments.SubGaussian

/-! The quadratic ring increment law has a width-uniform Gaussian
tail for each coordinate and a union bound for the increment cube. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators Matrix InnerProductSpace NNReal

namespace NHBandPoisson

theorem hasSubgaussianMGF_of_centered_hasGaussianLaw_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (hMean : (∫ x, X x ∂μ) = 0) {v : ℝ≥0} (hVar : variance X μ ≤ (v:ℝ)) :
    HasSubgaussianMGF X v μ := by
  have hM := hX.map_eq_gaussianReal
  change μ.map X = gaussianReal (∫ x, X x ∂μ) (variance X μ).toNNReal at hM
  rw [hMean] at hM
  constructor
  · intro t
    have hE : Measurable (fun x : ℝ ↦ Real.exp (t*x)) := by fun_prop
    change Integrable ((fun x : ℝ ↦ Real.exp (t*x)) ∘ X) μ
    rw [← integrable_map_measure hE.aestronglyMeasurable hX.aemeasurable,hM]
    exact integrable_exp_mul_gaussianReal t
  · intro t
    rw [← mgf_id_map hX.aemeasurable,hM,mgf_id_gaussianReal]
    simp only [Real.coe_toNNReal _ (variance_nonneg _ _),zero_mul,zero_add]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hVar (sq_nonneg t)) (by norm_num))

theorem measureReal_abs_gt_le_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF X v μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {x | r < |X x|} ≤ 2*Real.exp (-r^2/(2*(v:ℝ))) := by
  have hSub : {x | r < |X x|} ⊆ {x | r ≤ X x} ∪ {x | r ≤ (-X) x} := by
    intro x hx
    rcases lt_abs.mp (show r < |X x| from hx) with h₁ | h₂
    · exact Or.inl h₁.le
    · exact Or.inr h₂.le
  exact ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans
    ((add_le_add (h.measure_ge_le hr) (h.neg.measure_ge_le hr)).trans_eq (by ring))

theorem centeredIncrement_eq_inner_indicator {ℓ : ℕ} (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin ℓ)) :
    quadraticRingCenteredIncrement x i =
      ⟪WithLp.toLp 2 (centeredIndicatorDirection {i}).val,x⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply',RCLike.conj_to_real,centeredIndicatorDirection_apply,Finset.card_singleton,
    Nat.cast_one,Finset.mem_singleton]
  simp_rw [sub_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold quadraticRingCenteredIncrement
  ring

set_option maxHeartbeats 6200000 in
theorem hasSubgaussianMGF_quadraticRingCenteredIncrement {q δ W : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    {ℓ : ℕ} (i : Fin ℓ) :
    HasSubgaussianMGF (fun x ↦ quadraticRingCenteredIncrement x i)
      (1/(W*(2*δ/9)):ℝ).toNNReal (quadraticRingReferenceGaussian q W ℓ) := by
  let μ := quadraticRingReferenceGaussian q W ℓ
  let a := 2*δ/9
  let v : ℝ≥0 := (1/(W*a)).toNNReal
  have ha : 0 < a := by unfold a; positivity
  have hv : (v:ℝ) = 1/(W*a) := Real.coe_toNNReal _ (by positivity)
  let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  let u := (centeredIndicatorDirection {i}).val
  let z : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 u
  let D : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ := innerSL ℝ z
  have hD (x : EuclideanSpace ℝ (Fin ℓ)) : D x = quadraticRingCenteredIncrement x i :=
    (centeredIncrement_eq_inner_indicator i x).symm
  have hLaw : HasGaussianLaw (fun x ↦ D x) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun D
  have hMean : (∫ x, D x ∂μ) = 0 := by
    rw [show (∫ x, D x ∂μ) = D (∫ x, x ∂μ) from D.integral_comp_comm IsGaussian.integrable_id]
    have hμ : (∫ x, x ∂μ) = 0 := by unfold μ quadraticRingReferenceGaussian; exact integral_id_multivariateGaussian
    rw [hμ,map_zero]
  have hU : (∑ j, u j^2) ≤ 1 := by
    have h := dot_centeredIndicatorDirections ({i}:Finset (Fin ℓ)) {i}
    simp only [Finset.inter_self,Finset.card_singleton,Nat.cast_one,one_mul] at h
    change (∑ j, u j*u j) = 1-1/(ℓ:ℝ) at h
    simp_rw [pow_two]
    rw [h]
    exact sub_le_self _ (by positivity)
  let K : Matrix (Fin ℓ) (Fin ℓ) ℝ := W⁻¹ • (flatScorePrecision q ℓ)⁻¹
  have hK : K.PosSemidef :=
    (posDef_flatScorePrecision hq hδ hδ' hBulk ℓ).inv.posSemidef.smul (inv_nonneg.mpr hW.le)
  have hV : variance (fun x ↦ D x) μ ≤ (v:ℝ) := by
    rw [← covariance_self D.continuous.measurable.aemeasurable]
    change cov[fun x ↦ ⟪z,x⟫_ℝ,fun x ↦ ⟪z,x⟫_ℝ;multivariateGaussian 0 K] ≤ _
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_multivariateGaussian hK]
    change u ⬝ᵥ ((W⁻¹ • (flatScorePrecision q ℓ)⁻¹) *ᵥ u) ≤ (v:ℝ)
    rw [Matrix.smul_mulVec,dotProduct_smul,hv]
    have hu : u ⬝ᵥ ((flatScorePrecision q ℓ)⁻¹ *ᵥ u) ≤ 1/a :=
      (dotProduct_flatScorePrecision_inv_mulVec_le hq hδ hδ' hBulk u).trans
      (div_le_div_of_nonneg_right hU ha.le)
    exact (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hW.le)).trans_eq (by field_simp)
  simpa only [hD] using hasSubgaussianMGF_of_centered_hasGaussianLaw_le hLaw hMean hV

set_option maxHeartbeats 6200000 in
theorem measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le {q δ W r : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (hr : 0 ≤ r) (k : ℕ) :
    (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1))).real
      (incrementCube (k+1) r)ᶜ ≤
        2*((k+1:ℕ):ℝ)*Real.exp (-(W*(2*δ/9)*r^2/2)) := by
  let ℓ := k+1
  let μ := quadraticRingReferenceGaussian q W ℓ
  let F := Prod.fst ∘ (addRingMeanEquiv k).symm
  let E (i : Fin ℓ) := {x : EuclideanSpace ℝ (Fin ℓ) | r < |quadraticRingCenteredIncrement x i|}
  let a := 2*δ/9
  let v : ℝ≥0 := (1/(W*a)).toNNReal
  have ha : 0 < a := by unfold a; positivity
  have hv : (v:ℝ) = 1/(W*a) := Real.coe_toNNReal _ (by positivity)
  let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  have hOne (i : Fin ℓ) : μ.real (E i) ≤ 2*Real.exp (-(W*a*r^2/2)) := by
    have h := measureReal_abs_gt_le_of_subgaussian
      (hasSubgaussianMGF_quadraticRingCenteredIncrement hq hδ hδ' hBulk hW i) hr
    simp only [← show v = (1/(W*(2*δ/9)):ℝ).toNNReal from rfl,hv] at h
    simpa only [E, μ, show -r^2/(2*(1/(W*a))) = -(W*a*r^2/2) by field_simp] using h
  have hF : Measurable F := measurable_fst.comp (addRingMeanEquiv k).symm.continuous.measurable
  change (μ.map F).real (incrementCube ℓ r)ᶜ ≤ _
  rw [map_measureReal_apply hF (measurableSet_incrementCube _ _).compl]
  have hUnion : F ⁻¹' (incrementCube ℓ r)ᶜ = ⋃ i, E i := by
    ext x
    rw [mem_preimage,mem_compl_iff,mem_iUnion]
    have hEq : F x = ⟨quadraticRingCenteredIncrement x,sum_quadraticRingCenteredIncrement x⟩ :=
      addRingMeanEquiv_symm_fst _ _
    rw [hEq]
    change (¬∀ i, |quadraticRingCenteredIncrement x i| ≤ r) ↔
      ∃ i, r < |quadraticRingCenteredIncrement x i|
    simp only [not_forall,not_le]
  rw [hUnion]
  calc
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin ℓ, (2*Real.exp (-(W*a*r^2/2))) := Finset.sum_le_sum fun i _ ↦ hOne i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ℓ,a]
      ring

end NHBandPoisson
