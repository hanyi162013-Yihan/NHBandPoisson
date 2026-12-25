module

public import NHBandPoisson.SchurFlagComplementMomentBound
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Continuity in the Schur entries for the Gaussian complementary moment at full-rank flags. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "U" => ComplexUnitary R

theorem continuous_schurFlagRingSchurCost_fixedFrame (d : R ≃ Site W L)
    (Q : Matrix R (Fin k) ℂ) : Continuous (schurFlagRingSchurCost d Q) := by
  unfold schurFlagRingSchurCost
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun A : Matrix (Fin k) (Fin k) ℂ ↦
      Aᴴ * schurFlagRingBlockMass d Q i * A * (schurFlagRingBlockCovariance d Q i)⁻¹) :=
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id).matrix_mul
      continuous_const
  exact Complex.continuous_re.comp h.matrix_trace

private theorem continuous_schurFlagSplitRowsMatrix
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) :
    Continuous (schurFlagSplitRowsMatrix S q) := by
  apply continuous_matrix
  intro r s
  have h (x : SchurFlagSplitRows S q) :
      schurFlagSplitRowsMatrix S q x r s =
        if hs : S r s then x r ((schurFlagSupportedRowEquiv S q r).symm ⟨s,hs⟩) else 0 := by
    let p : SchurFlagRows R k × SchurFlagFreeRows S q :=
      (fun i j ↦ x i (.inl j),fun i j ↦ x i (.inr j))
    have he : schurFlagSplitRowsMatrix S q x =
        assembleSchurFlagSupportedRows S (schurFlagJoinSupportedRows S q p) := by
      unfold schurFlagSplitRowsMatrix schurFlagSplitMatrix
      rw [LinearEquiv.symm_apply_apply,assembleSchurFlagSupportedRows_join]
    rw [he,assembleSchurFlagSupportedRows,Matrix.of_apply]
    by_cases hs : S r s
    · simp only [dite_eq_left hs,schurFlagJoinSupportedRows]
      generalize (schurFlagSupportedRowEquiv S q r).symm ⟨s,hs⟩ = j
      cases j <;> rfl
    · simp [hs]
  simp_rw [h]
  by_cases hs : S r s
  · simp only [dite_eq_left hs]
    exact (continuous_apply _).comp (continuous_apply r)
  · simp only [dite_eq_right hs]
    exact continuous_const

private theorem continuous_schurFlagIntrinsicRegressionMap_fixedFrame
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (Q : Matrix R (Fin k) ℂ) :
    Continuous (fun p : Matrix (Fin k) (Fin k) ℂ × SchurFlagSplitRows S q ↦
      schurFlagIntrinsicRegressionMap S q (Q,p.1) p.2) := by
  apply continuous_pi
  intro r
  let C := schurFlagSplitConstraint S q Q r
  let Ω := Matrix (Fin k) (Fin k) ℂ × SchurFlagSplitRows S q
  have ht : Continuous (fun p : Ω ↦ (Q*p.1) r) :=
    (continuous_apply r).comp (continuous_const.matrix_mul continuous_fst)
  have hx : Continuous (fun p : Ω ↦ p.2 r) := (continuous_apply r).comp continuous_snd
  have h : Continuous (fun p : Ω ↦ gaussianConstraintLift C ((Q*p.1) r)) :=
    continuous_const.matrix_mulVec (continuous_const.matrix_mulVec ht)
  have hl : Continuous (fun p : Ω ↦ gaussianConstraintLift C (C *ᵥ p.2 r)) :=
    continuous_const.matrix_mulVec (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec hx))
  change Continuous (fun p : Ω ↦ p.2 r - gaussianConstraintLift C (C *ᵥ p.2 r) +
    gaussianConstraintLift C ((Q*p.1) r))
  exact (hx.sub hl).add h

private theorem continuous_schurFlagComplementWeight_fixedFrame
    (u : U) {Y : Type*} [TopologicalSpace Y]
    {z : Y → Z} (hz : Continuous z) {X : Y → Matrix R R ℂ} (hX : Continuous X) :
    Continuous (fun y ↦ schurFlagUnitaryComplementDetWeight u (z y) (X y)) := by
  unfold schurFlagUnitaryComplementDetWeight
  apply ENNReal.continuous_ofReal.comp
  apply continuous_finsetProd
  intro j _
  have hD : Continuous (fun y ↦ (u.valᴴ * X y * u.val).toBlocks₂₂) :=
    ((continuous_const.matrix_mul hX).matrix_mul continuous_const).matrix_submatrix _ _
  have hZ : Continuous (fun y ↦ z y j • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
    ((continuous_apply j).comp hz).smul continuous_const
  exact ((hD.sub hZ).matrix_det.norm).pow _

private theorem continuous_schurFlagComplementSample_fixedFrame
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (u : U) :
    Continuous (fun p : (Z × P) × SchurFlagSplitRows S q ↦
      schurFlagUnitaryComplementDetWeight u p.1.1
        (schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q
          (schurFlagUnitaryColumns u,schurFlagUpperOfSpectral p.1.1 p.1.2) p.2))) := by
  let Ω := (Z × P) × SchurFlagSplitRows S q
  let g (p : Ω) := (schurFlagUpperOfSpectral p.1.1 p.1.2,p.2)
  have hg : Continuous g := (continuous_schurFlagUpperOfSpectral.comp continuous_fst).prodMk continuous_snd
  let X (p : Ω) := schurFlagSplitRowsMatrix S q
    (schurFlagIntrinsicRegressionMap S q (schurFlagUnitaryColumns u,(g p).1) (g p).2)
  have hX : Continuous X := (continuous_schurFlagSplitRowsMatrix S q).comp
    ((continuous_schurFlagIntrinsicRegressionMap_fixedFrame S q (schurFlagUnitaryColumns u)).comp hg)
  exact continuous_schurFlagComplementWeight_fixedFrame u
    (z := fun p : Ω ↦ p.1.1) (X := X) (continuous_fst.comp continuous_fst) hX

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuous_schurFlagHaarDetMoment_of_fullRank
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (σ : ℝ≥0) (u : U)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    Continuous (fun p : Z × P ↦ schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q σ u p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let S := schurFlagReindexedRingSupport d
  let Q := schurFlagUnitaryColumns u
  let A (p : Z × P) := schurFlagUpperOfSpectral p.1 p.2
  let α (p : Z × P) := schurFlagRingSchurCost d Q (A p)
  let μ := schurFlagRegressionSampleLaw S q σ
  let C := schurFlagComplementMomentConstant k m
  let E (x : SchurFlagSplitRows S q) := ∑ r, directionLengthSq (x r)
  let X (p : Z × P) (x : SchurFlagSplitRows S q) :=
    schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,A p) x)
  let F (p : Z × P) (x : SchurFlagSplitRows S q) := schurFlagUnitaryComplementDetWeight u p.1 (X p x)
  have hA : Continuous A := continuous_schurFlagUpperOfSpectral
  have hα : Continuous α := (continuous_schurFlagRingSchurCost_fixedFrame d Q).comp hA
  have hα₀ (p : Z × P) : 0 ≤ α p := by
    have h := trace_conjTranspose_mul_le_schurFlagRingSchurCost d q hW Q (A p)
      (schurFlagUnitaryColumns_gram u) hV
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq] at h
    exact (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans h
  let J (p : (Z × P) × SchurFlagSplitRows S q) := F p.1 p.2
  have hJoint : Continuous J := continuous_schurFlagComplementSample_fixedFrame S q u
  have hMeas (p : Z × P) : Measurable (F p) := by
    let K (x : SchurFlagSplitRows S q) := (p,x)
    have hK : Continuous K := continuous_const.prodMk continuous_id
    change Measurable (J ∘ K)
    exact (hJoint.comp hK).measurable
  have hCont (x : SchurFlagSplitRows S q) : Continuous (fun p : Z × P ↦ F p x) := by
    let K (p : Z × P) := (p,x)
    have hK : Continuous K := continuous_id.prodMk continuous_const
    change Continuous (J ∘ K)
    exact hJoint.comp hK
  let B (x : SchurFlagSplitRows S q) :=
    ENNReal.ofReal (C*(2+α p₀)^(k*m))*ENNReal.ofReal ((1+E x)^(k*m))
  have hB : (∫⁻ x, B x ∂μ) ≠ ⊤ := by
    unfold B
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_schurFlagRegressionSampleLaw_energy_pow_ne_top S q σ _)
  have hC : 0 ≤ C := by unfold C schurFlagComplementMomentConstant; positivity
  have hDom : ∀ᶠ p in 𝓝 p₀, ∀ᵐ x ∂μ, F p x ≤ B x := by
    filter_upwards [(hα.tendsto p₀).eventually_lt_const (lt_add_one (α p₀))] with p hp
    refine Eventually.of_forall fun x ↦ ?_
    have hx : 0 ≤ E x := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h := schurFlagUnitaryComplementDetWeight_regression_le d q hW u p.1 p.2 hV x
    refine h.trans ?_
    change ENNReal.ofReal (C*(1+α p+E x)^(k*m)) ≤ B x
    have hL : 1+α p+E x ≤ (2+α p₀)*(1+E x) := by
      nlinarith only [hp,hx,hα₀ p₀,mul_nonneg (hα₀ p₀) hx]
    have hCP : 0 ≤ C*(2+α p₀)^(k*m) :=
      mul_nonneg hC (pow_nonneg (by linarith only [hα₀ p₀]) _)
    unfold B
    rw [← ENNReal.ofReal_mul hCP,mul_assoc,← mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [hα₀ p,hx]) hL _) hC)
  change Tendsto (fun p ↦ ∫⁻ x, F p x ∂μ) (𝓝 p₀) (𝓝 (∫⁻ x, F p₀ x ∂μ))
  exact tendsto_lintegral_filter_of_dominated_convergence B (Eventually.of_forall hMeas) hDom hB
    (Eventually.of_forall fun x ↦ (hCont x).tendsto p₀)

end NHBandPoisson
