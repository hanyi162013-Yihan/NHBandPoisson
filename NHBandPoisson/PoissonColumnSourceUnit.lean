module

public import NHBandPoisson.PoissonColumnSource
public import NHBandPoisson.PinnedResolventKernel
public import NHBandPoisson.GaussianRowMark
public import NHBandPoisson.PinnedLineChart

/-! The last paragraph of Section 4.1 with a unit kernel vector.
The row pairing is an affine shift of a circular Gaussian. The complex
variance is twice the variance of one real coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def poissonColumnRefresh (Q : BandMatrix W n) (i : Site W n)
    (x : AdjacentRowColumns OpenAdjacent i → ℂ) :=
  addGaussianRow Q i (Function.Embedding.subtype (fun j ↦ OpenAdjacent i.1 j.1)) x

def poissonColumnPairing (Q : BandMatrix W n) (w : ℂ) (i : Site W n) (v : BandVector W n)
    (x : AdjacentRowColumns OpenAdjacent i → ℂ) :=
  (shiftedBandMatrix (poissonColumnRefresh Q i x) w *ᵥ v) i

private theorem pairing_eq (Q : BandMatrix W n) (w : ℂ) (i : Site W n) (v : BandVector W n)
    (x : AdjacentRowColumns OpenAdjacent i → ℂ) :
    poissonColumnPairing Q w i v x =
      gaussianRowAction (fun j : AdjacentRowColumns OpenAdjacent i ↦ v j.val) x +
        (shiftedBandMatrix Q w *ᵥ v) i := by
  simp only [poissonColumnPairing,poissonColumnRefresh,shiftedBandMatrix,addGaussianRow,
    Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.sum_mulVec,Matrix.single_mulVec_eq,
    Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,Pi.single_eq_same,
    smul_eq_mul,mul_one,gaussianRowAction,mul_comm (x _)]
  change ((Q *ᵥ v) i + gaussianRowAction (fun j ↦ v j.val) x - _) = _
  unfold gaussianRowAction
  ring

/-- Center the actual pairing by its deterministic shift. The total
complex variance is the active block mass divided by 3W. -/
theorem poisson_column_source_gaussian (hW : 0 < W) (Q : BandMatrix W n) (w : ℂ)
    (i : Site W n) (v : BandVector W n) :
    ∃ σ : ℝ≥0, 2 * (σ : ℝ) = (∑ b ∈ revisedCoreBlocks i.1, blockMass v b) / (3*W) ∧
      (Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent i ↦ entryLaw W)).map
        (fun x ↦ poissonColumnPairing Q w i v x - (shiftedBandMatrix Q w *ᵥ v) i) =
        circularGaussian σ := by
  let a (j : AdjacentRowColumns OpenAdjacent i) := v j.val
  refine ⟨gaussianRowActionVariance ((6*(W:ℝ≥0))⁻¹) a,?_,?_⟩
  · rw [← poisson_column_source_mass]
    simp only [gaussianRowActionVariance,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_pow,
      coe_nnnorm,← Finset.mul_sum,a]
    push_cast
    field_simp
    ring
  · simp_rw [pairing_eq,add_sub_cancel_right,entryLaw_eq_circularGaussian]
    exact map_gaussianRowAction_circularGaussian _ a

private theorem source_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hF : Measurable F) (h₀ : ∀ x, 0 ≤ F x) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ B := by
  have hn : 0 ≤ᵐ[μ] F := ae_of_all _ h₀
  refine ⟨⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hF.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)

/-- The conditional expectation of the reciprocal modulus is finite.
An arbitrary deterministic shift is permitted. -/
theorem poisson_column_source_reciprocal (hW : 0 < W) (Q : BandMatrix W n) (w : ℂ)
    (i : Site W n) (v : BandVector W n) (hi : v i ≠ 0) :
    let μ := Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent i ↦ entryLaw W)
    Integrable (fun x ↦ ‖poissonColumnPairing Q w i v x‖⁻¹) μ ∧
    (∫ x, ‖poissonColumnPairing Q w i v x‖⁻¹ ∂μ) ≤
      3 * Real.sqrt (3 * W / ∑ b ∈ revisedCoreBlocks i.1, blockMass v b) := by
  intro μ
  let a (j : AdjacentRowColumns OpenAdjacent i) := v j.val
  let b := (shiftedBandMatrix Q w *ᵥ v) i
  let s : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  have ha : ∃ j, a j ≠ 0 := ⟨⟨i,Or.inl rfl⟩,hi⟩
  have h := lintegral_gaussianRowAction_inverseSquaredPower_le (by unfold s; positivity : 0 < s)
    a ha (-b) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hm : Measurable (fun x ↦ ‖poissonColumnPairing Q w i v x‖⁻¹) := by
    simp_rw [pairing_eq]
    exact ((continuous_gaussianRowAction a).add continuous_const).norm.measurable.inv
  apply source_integrable hm (fun _ ↦ by positivity) (by positivity)
  have he (x : AdjacentRowColumns OpenAdjacent i → ℂ) :
      (‖gaussianRowAction a x - -b‖^2) ^ (-(1/2:ℝ)) = ‖poissonColumnPairing Q w i v x‖⁻¹ := by
    rw [Real.rpow_neg (sq_nonneg _),← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _),
      sub_neg_eq_add,pairing_eq]
  simp_rw [he] at h
  unfold μ
  simp_rw [entryLaw_eq_circularGaussian]
  refine h.trans_eq ?_
  rw [show 1+(1-(1/2:ℝ))⁻¹ = 3 by norm_num,Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow,← Real.sqrt_inv,← poisson_column_source_mass]
  have hs : (2*(s:ℝ))⁻¹ = 3*(W:ℝ) := by
    unfold s
    push_cast
    field_simp
    ring
  rw [mul_inv_rev,hs,mul_comm _ (3*(W:ℝ)),div_eq_mul_inv]

/-- A unit kernel vector can be chosen from the exterior alone. -/
theorem poisson_column_source_unit_exists (Q : BandMatrix W n) (w : ℂ) (i : Site W n)
    (hQ : (principalMinor (shiftedBandMatrix Q w) i).det ≠ 0) :
    ∃ v : BandVector W n, totalMass v = 1 ∧
      ∀ j, j ≠ i → (shiftedBandMatrix Q w *ᵥ v) j = 0 := by
  let v := pinnedRowCandidate Q w i
  have hv : v ≠ 0 := by
    intro h
    simpa only [v,pinnedRowCandidate_at_pin,Pi.zero_apply,one_ne_zero] using congrFun h i
  refine ⟨unitLineRepresentative v,totalMass_unitLineRepresentative hv,?_⟩
  intro j hj
  rw [unitLineRepresentative,Matrix.mulVec_smul]
  simp [v,shiftedBandMatrix_mulVec_pinnedRowCandidate Q w i hQ,Pi.single_eq_of_ne hj]

private theorem pin_ne_zero (Q : BandMatrix W n) (w : ℂ) (i : Site W n)
    (hQ : (principalMinor (shiftedBandMatrix Q w) i).det ≠ 0)
    (v : BandVector W n) (hv : totalMass v = 1)
    (hK : ∀ j, j ≠ i → (shiftedBandMatrix Q w *ᵥ v) j = 0) : v i ≠ 0 := by
  intro h
  have hz := eq_smul_pinnedRowCandidate_of_retainedEquations Q w i hQ v hK
  rw [h,zero_smul] at hz
  simp [hz,totalMass,blockMass] at hv

/-- For any unit representative R of the deleted-row kernel, the
refreshed matrix is invertible and its source column is R/(aR) almost surely. -/
theorem ae_poisson_column_source_identity (hW : 0 < W) (Q : BandMatrix W n) (w : ℂ)
    (i : Site W n) (hQ : (principalMinor (shiftedBandMatrix Q w) i).det ≠ 0)
    (v : BandVector W n) (hv : totalMass v = 1)
    (hK : ∀ j, j ≠ i → (shiftedBandMatrix Q w *ᵥ v) j = 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent i ↦ entryLaw W),
      (shiftedBandMatrix (poissonColumnRefresh Q i x) w).det ≠ 0 ∧
      poissonColumnPairing Q w i v x ≠ 0 ∧
      (shiftedBandMatrix (poissonColumnRefresh Q i x) w)⁻¹.col i =
        (poissonColumnPairing Q w i v x)⁻¹ • v := by
  let e := Function.Embedding.subtype (fun j : Site W n ↦ OpenAdjacent i.1 j.1)
  have hi : i ∈ Set.range e := ⟨⟨i,Or.inl rfl⟩,rfl⟩
  have hp := pin_ne_zero Q w i hQ v hv hK
  simp_rw [entryLaw_eq_circularGaussian]
  filter_upwards [ae_pinnedRowResidual_addGaussianRow_ne_zero Q w i e hi
    (by positivity : (0:ℝ≥0) < (6*(W:ℝ≥0))⁻¹)] with x hx
  let M := poissonColumnRefresh Q i x
  have hm : (principalMinor (shiftedBandMatrix M w) i).det ≠ 0 := by
    rwa [show principalMinor (shiftedBandMatrix M w) i = _ from
      shiftedPrincipalMinor_addGaussianRow Q w i e x]
  have hM := shiftedBandMatrix_det_ne_zero_of_pinnedResidual M w i hm hx
  have hR : v = v i • pinnedRowCandidate M w i := by
    rw [show pinnedRowCandidate M w i = _ from pinnedRowCandidate_addGaussianRow Q w i e x]
    exact eq_smul_pinnedRowCandidate_of_retainedEquations Q w i hQ v hK
  have he : poissonColumnPairing Q w i v x = v i * pinnedRowResidual M w i := by
    change (shiftedBandMatrix M w *ᵥ v) i = _
    conv_lhs => rw [hR,Matrix.mulVec_smul]
    rfl
  refine ⟨hM,he.symm ▸ mul_ne_zero hp hx,?_⟩
  change (shiftedBandMatrix M w)⁻¹.col i = _
  rw [resolventColumn_eq_inv_residual_smul_candidate M w i hm hM,he,mul_inv_rev,
    mul_smul,← inv_smul_smul₀ hp (pinnedRowCandidate M w i),← hR]

/-- Conditional first moment in the unit-vector notation of Section 4.1. -/
theorem poisson_column_source_unit (hW : 0 < W) (Q : BandMatrix W n) (w : ℂ)
    (i : Site W n) (hQ : (principalMinor (shiftedBandMatrix Q w) i).det ≠ 0)
    (v : BandVector W n) (hv : totalMass v = 1)
    (hK : ∀ j, j ≠ i → (shiftedBandMatrix Q w *ᵥ v) j = 0) (k : Fin n) :
    let μ := Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent i ↦ entryLaw W)
    let F := fun x ↦ Real.sqrt (blockMass
      ((shiftedBandMatrix (poissonColumnRefresh Q i x) w)⁻¹.col i) k)
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ 3 * Real.sqrt (3 * W) * poissonColumnSourceRatio i k v ∧
      (∫ x, F x ∂μ) ≤ 3 * Real.sqrt (3 * W) * probeMassRatio i k v := by
  intro μ F
  have hi := pin_ne_zero Q w i hQ v hv hK
  have hs : 0 < blockMass v i.1 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (f:=fun a : Fin W ↦ ‖v (i.1,a)‖^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.2))
  let g := fun x ↦ ‖poissonColumnPairing Q w i v x‖⁻¹
  obtain ⟨hg,h⟩ := poisson_column_source_reciprocal hW Q w i v hi
  have hF : F =ᵐ[μ] fun x ↦ Real.sqrt (blockMass v k) * g x := by
    filter_upwards [ae_poisson_column_source_identity hW Q w i hQ v hv hK] with x hx
    have hmul (c : ℂ) : blockMass (c • v) k = ‖c‖^2 * blockMass v k := by
      simp only [blockMass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
    dsimp only [F,g]
    rw [hx.2.2,hmul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),norm_inv,mul_comm]
  have hb : 0 ≤ blockMass v k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmean : (∫ x, F x ∂μ) ≤ 3 * Real.sqrt (3 * W) * poissonColumnSourceRatio i k v := by
    rw [integral_congr_ae hF,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
    rw [poissonColumnSourceRatio,Real.sqrt_div (by positivity),Real.sqrt_div hb]
    ring
  exact ⟨(hg.const_mul _).congr hF.symm,hmean,hmean.trans
    (mul_le_mul_of_nonneg_left (poisson_column_source_ratio_le i k v hs) (by positivity))⟩

end NHBandPoisson
