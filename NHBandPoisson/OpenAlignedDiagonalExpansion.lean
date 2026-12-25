module

public import NHBandPoisson.OpenAlignedAmplitude

/-! Expand the deterministic transverse shifts and distribute the amplitude mean among the remaining rows. -/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Centered covariance in every row and the amplitude mean in each distinguished row. -/
noncomputable def openAmplitudeMeanMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) : BandMatrix W ℓ :=
  openCenteredAlignedMoment b a μ r +
    (if r.2 = a then
      Matrix.vecMulVec (openScaledAlignedMean b a z μ r) (star (openScaledAlignedMean b a z μ r))
    else 0)

/-- The deterministic transverse part consists just of diagonal second moments. -/
theorem openScaledAlignedMoments_eq_amplitudeMean_add_diagonal (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) :
    openScaledAlignedMoments b a z μ r = openAmplitudeMeanMoments b a z μ r +
      coordinateMoment r (if r.2 = a then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  rw [openScaledAlignedMoments_eq_centered_add_mean]
  unfold openAmplitudeMeanMoments
  by_cases hr : r.2 = a
  · simp only [hr, ite_true]
    have h : coordinateMoment r 0 = 0 := by ext c d; simp [coordinateMoment]
    rw [h, add_zero]
  · simp only [hr, ite_false, add_zero]
    rw [openScaledAlignedMean_transverse_row b a z μ r hr]
    congr 1
    ext c d
    by_cases hc : c = r <;> by_cases hd : d = r <;>
      simp [coordinateMoment, Matrix.vecMulVec_apply, hc, hd, Complex.mul_conj']

/-- In each term, remove the selected transverse rows and matching columns. -/
theorem determinantMoment_openAligned_transverseDiagonal_expansion (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) :
    determinantMoment (openScaledAlignedMoments b a z μ) =
      ∑ s ∈ transverseDiagonalSubsets (ℓ := ℓ) a, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s.card *
        determinantMoment (fun r : {i : Site W ℓ // i ∉ s} ↦
          (openAmplitudeMeanMoments b a z μ r.val).submatrix Subtype.val Subtype.val) := by
  let c (r : Site W ℓ) : ℂ := if r.2 = a then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ)
  have h : openScaledAlignedMoments b a z μ =
      fun r ↦ openAmplitudeMeanMoments b a z μ r + coordinateMoment r (c r) :=
    funext (openScaledAlignedMoments_eq_amplitudeMean_add_diagonal b a z μ)
  rw [h, determinantMoment_add_rows]
  simp_rw [determinantMoment_coordinate_subset]
  rw [← Finset.sum_subset (Finset.subset_univ (transverseDiagonalSubsets (ℓ := ℓ) a))]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hS : ∀ r ∈ s, r.2 ≠ a := (Finset.mem_filter.mp hs).2
    have hC : (∏ r ∈ s, c r) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun r hr ↦ ite_eq_right (hS r hr)
    rw [hC]
  · intro s _ hs
    have hn : ¬ ∀ r ∈ s, r.2 ≠ a := by simpa [transverseDiagonalSubsets] using hs
    push Not at hn
    obtain ⟨r, hr, ha⟩ := hn
    have hz : c r = 0 := ite_eq_left ha
    rw [Finset.prod_eq_zero hr hz, zero_mul]

/-- Row moments after spreading the distinguished mean among all surviving
rows of its block. -/
noncomputable def openSpreadAlignedMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (s : Finset (Site W ℓ)) (r : {i : Site W ℓ // i ∉ s}) :
    Matrix {i : Site W ℓ // i ∉ s} {i : Site W ℓ // i ∉ s} ℂ :=
  let v (c : {i : Site W ℓ // i ∉ s}) := openScaledAlignedMean b a z μ (r.val.1, a) c.val
  (openCenteredAlignedMoment b a μ r.val).submatrix Subtype.val Subtype.val +
    (((survivingBlockRows s r.val.1).card : ℂ)⁻¹) • Matrix.vecMulVec v (fun c ↦ conj (v c))

/-- Mean spreading applies to each term after the transverse diagonal removal. -/
theorem determinantMoment_openSpreadAlignedMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k)
    (s : Finset (Site W ℓ)) (hs : s ∈ transverseDiagonalSubsets a) :
    determinantMoment (fun r : {i : Site W ℓ // i ∉ s} ↦
      (openAmplitudeMeanMoments b a z μ r.val).submatrix Subtype.val Subtype.val) =
      determinantMoment (openSpreadAlignedMoments b a z μ s) := by
  let I := {i : Site W ℓ // i ∉ s}
  let block (r : I) := r.val.1
  have hS : ∀ r ∈ s, r.2 ≠ a := (Finset.mem_filter.mp hs).2
  let center (k : Fin ℓ) : I := ⟨(k, a), fun h ↦ hS (k, a) h rfl⟩
  let M (r : I) : Matrix I I ℂ :=
    (openCenteredAlignedMoment b a μ r.val).submatrix Subtype.val Subtype.val
  let v (k : Fin ℓ) (c : I) := openScaledAlignedMean b a z μ (k, a) c.val
  have hM (i j : I) (h : block i = block j) : M i = M j := by
    unfold M
    rw [openCenteredAlignedMoment_eq_of_block_eq b a μ hμ h]
  have h := determinantMoment_spread_blockMeans M block center (fun _ ↦ rfl) hM v
    (fun k c ↦ conj (v k c))
  have hleft : (fun r : I ↦ (openAmplitudeMeanMoments b a z μ r.val).submatrix Subtype.val Subtype.val) =
      fun r : I ↦ M r + if r = center (block r) then Matrix.vecMulVec (v (block r))
        (fun c ↦ conj (v (block r) c)) else 0 := by
    funext r
    have he : r = center (block r) ↔ r.val.2 = a := by
      constructor
      · intro hr
        exact congrArg (fun t : I ↦ t.val.2) hr
      · intro hr
        exact Subtype.ext (Prod.ext rfl hr)
    by_cases hr : r.val.2 = a
    · have hrc : r.val = (block r, a) := Prod.ext rfl hr
      have hr' : r = center (block r) := he.mpr hr
      have hmean : openScaledAlignedMean b a z μ r.val = openScaledAlignedMean b a z μ (block r, a) :=
        congrArg (openScaledAlignedMean b a z μ) hrc
      ext c d
      simp only [openAmplitudeMeanMoments, ite_eq_left hr, ite_eq_left hr', Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, M, v, hmean]
    · have hr' : r ≠ center (block r) := fun h ↦ hr (he.mp h)
      simp only [openAmplitudeMeanMoments, ite_eq_right hr, ite_eq_right hr', add_zero, M]
  rw [hleft, h]
  rfl

end NHBandPoisson
