module

public import NHBandPoisson.SchurFlagSplitDensity
public import NHBandPoisson.SchurFlagGaussianRows

/-! The Gaussian row graphs in the supported entries of an affine chart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

def schurFlagFreeRowAction (V : Matrix R (Fin k) ℂ) (r : R) :
    Matrix (Fin k) (SchurFlagFreeLabel S q r) ℂ :=
  .of fun i j ↦ V j.val.val i

theorem schurFlagFreeMatrix_mul_apply (V : Matrix R (Fin k) ℂ)
    (b : SchurFlagFreeRows S q) (r : R) :
    (schurFlagFreeMatrix S q b * V) r = schurFlagFreeRowAction S q V r *ᵥ b r := by
  let f : SchurFlagFreeLabel S q r ↪ R :=
    (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have hf (j : R) (hj : j ∉ range f) : schurFlagFreeMatrix S q b r j = 0 := by
    by_cases hs : S r j
    · have he : (⟨j,hs⟩ : SchurFlagActiveLabel S r) ∈ range (q r) := by
        by_contra h
        exact hj ⟨⟨⟨j,hs⟩,h⟩,rfl⟩
      simp only [schurFlagFreeMatrix,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
        dite_eq_left hs,dite_eq_left he]
    · exact schurFlagFreeMatrix_apply_unsupported S q b r j hs
  funext i
  rw [Matrix.mul_apply,sum_eq_sum_embedding_of_zero_outside f _ (fun j hj ↦ by rw [hf j hj,zero_mul])]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change schurFlagFreeMatrix S q b r j.val.val * V j.val.val i = V j.val.val i * b r j
  rw [schurFlagFreeMatrix_apply_free S q b r j, mul_comm]

/-- Put a row's pivot entries first and its unsupported entries out of
the coordinate space. -/
def schurFlagGaussianGraphRows (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (b : SchurFlagFreeRows S q)
    (r : R) : Fin k ⊕ SchurFlagFreeLabel S q r → ℂ :=
  let a := schurFlagSupportedPivotEmbedding S q
  Sum.elim (schurFlagSolvePivots a V A (schurFlagFreeMatrix S q b) r) (b r)

theorem schurFlagGaussianGraphRows_eq (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (b : SchurFlagFreeRows S q) (r : R) :
    let P := schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) V r
    let B := P⁻¹ * schurFlagFreeRowAction S q V r
    schurFlagGaussianGraphRows S q V A b r =
      constraintKernelGraph B *ᵥ b r + gaussianConstraintPivotShift P ((V*A) r) := by
  intro P B
  have hG : constraintKernelGraph B = Matrix.fromRows (-B) 1 := by
    ext (i | i) j <;> rfl
  rw [hG,Matrix.fromRows_mulVec,Matrix.neg_mulVec,Matrix.one_mulVec]
  funext i
  cases i with
  | inl i =>
    change (P⁻¹ *ᵥ (V*A-schurFlagFreeMatrix S q b*V) r) i =
      (-(B *ᵥ b r)) i + (P⁻¹ *ᵥ (V*A) r) i
    change (P⁻¹ *ᵥ ((V*A) r - (schurFlagFreeMatrix S q b*V) r)) i = _
    rw [Matrix.mulVec_sub,schurFlagFreeMatrix_mul_apply S q,
      Matrix.mulVec_mulVec, Pi.sub_apply,Pi.neg_apply,sub_eq_add_neg,add_comm]
  | inr j =>
    change b r j = b r j + 0
    rw [add_zero]

theorem prod_entryDensity_schurFlagPivotCoordinates (W : ℕ) (p : SchurFlagRows R k) :
    (∏ i, entryDensity W (schurFlagPivotCoordinates k m p i)) =
      ∏ r : R, ∏ j : Fin k, entryDensity W (p r j) := by
  let e := schurFlagChartEntryEquiv k m
  calc
    _ = ∏ a : R × Fin k, entryDensity W (p a.1 a.2) := by
      exact e.prod_comp (fun a ↦ entryDensity W (p a.1 a.2))
    _ = _ := Fintype.prod_prod_type _

theorem schurFlagSplitDensity_graph (W : ℕ) (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (b : SchurFlagFreeRows S q) :
    let p := schurFlagSolvePivots (schurFlagSupportedPivotEmbedding S q) V A (schurFlagFreeMatrix S q b)
    schurFlagSplitDensity S q W (schurFlagPivotCoordinates k m p,b) =
      ∏ r : R, ∏ j : Fin k ⊕ SchurFlagFreeLabel S q r,
        entryDensity W (schurFlagGaussianGraphRows S q V A b r j) := by
  intro p
  rw [schurFlagSplitDensity,prod_entryDensity_schurFlagPivotCoordinates,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  exact (Fintype.prod_sum_type
    (fun j : Fin k ⊕ SchurFlagFreeLabel S q r ↦ entryDensity W (schurFlagGaussianGraphRows S q V A b r j))).symm

theorem prod_entryDensity_eq_radial {W : ℕ} (hW : 0 < W)
    {J : Type*} [Fintype J] (x : J → ℂ) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    (∏ j : J, entryDensity W (x j)) =
      ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ ^ Fintype.card J *
        Real.exp (-directionLengthSq x / (2 * (σ : ℝ)))) := by
  intro σ
  have hσ : 0 < σ := by positivity
  let a : ℝ := 2 * Real.pi * (σ : ℝ)
  have ha : 0 < a := by positivity
  have hOne (j : J) : entryDensity W (x j) =
      ENNReal.ofReal (a⁻¹ * Real.exp (-‖x j‖ ^ 2 / (2 * (σ : ℝ)))) := by
    change circularGaussianDensity σ (x j) = _
    exact circularGaussianDensity_eq_radial hσ (x j)
  simp_rw [hOne]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum]
  congr 3
  rw [directionLengthSq,← Finset.sum_div,Finset.sum_neg_distrib]

end NHBandPoisson
