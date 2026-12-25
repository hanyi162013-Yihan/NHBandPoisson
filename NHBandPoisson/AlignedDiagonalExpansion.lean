module

public import NHBandPoisson.AlignedCovariance
public import NHBandPoisson.DeterminantDiagonalSubset
public import NHBandPoisson.BlockMeanSpread

/-! Remove the transverse deterministic shifts and spread the amplitude means. -/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Centered covariance in every row and the amplitude mean in each distinguished row. -/
noncomputable def alignedAmplitudeMeanMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) : BandMatrix W ℓ :=
  centeredAlignedRowMoment b a z μ r +
    (if r.2 = a then
      Matrix.vecMulVec (scaledAlignedMean b a z μ r) (fun c ↦ conj (scaledAlignedMean b a z μ r c))
    else 0)

private theorem scaledAlignedMean_eq_single_of_transverse (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hb : μ b = 1) (r : Site W ℓ) (hr : r.2 ≠ a) :
    scaledAlignedMean b a z μ r = Pi.single r (-z) := by
  funext c
  by_cases hc : c.2 = a
  · have hrc : c ≠ r := fun h ↦ hr (congrArg Prod.snd h ▸ hc)
    simp [scaledAlignedMean, jacobianRowMean_aligned_amplitude_of_transverse_row b a z μ hb r c hr hc,
      hrc]
  · rw [scaledAlignedMean, jacobianRowMean_aligned_transverse b a z μ hb r c hc]
    by_cases hrc : r = c
    · subst c
      simp [alignedColumnFactors, hc]
    · simp [alignedColumnFactors, hc, hrc, Ne.symm hrc]

/-- The deterministic transverse part consists just of diagonal second moments. -/
theorem alignedScaledRowMoments_eq_amplitudeMean_add_diagonal (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hb : μ b = 1) (r : Site W ℓ) :
    alignedScaledRowMoments b a z μ r = alignedAmplitudeMeanMoments b a z μ r +
      coordinateMoment r (if r.2 = a then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  rw [alignedScaledRowMoments_eq_centered_add_mean]
  unfold alignedAmplitudeMeanMoments
  by_cases hr : r.2 = a
  · simp only [hr, ite_true]
    have h : coordinateMoment r 0 = 0 := by ext c d; simp [coordinateMoment]
    rw [h, add_zero]
  · simp only [hr, ite_false, add_zero]
    rw [scaledAlignedMean_eq_single_of_transverse b a z μ hb r hr]
    congr 1
    ext c d
    by_cases hc : c = r <;> by_cases hd : d = r <;>
      simp [coordinateMoment, Matrix.vecMulVec_apply, hc, hd, Complex.mul_conj']

/-- Only the transverse sites can be selected as deterministic diagonals. -/
def transverseDiagonalSubsets (a : Fin W) : Finset (Finset (Site W ℓ)) :=
  Finset.univ.filter (fun s ↦ ∀ r ∈ s, r.2 ≠ a)

/-- In each term, remove the selected transverse rows and matching columns. -/
theorem determinantMoment_aligned_transverseDiagonal_expansion (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hb : μ b = 1) :
    determinantMoment (alignedScaledRowMoments b a z μ) =
      ∑ s ∈ transverseDiagonalSubsets (ℓ := ℓ) a, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s.card *
        determinantMoment (fun r : {i : Site W ℓ // i ∉ s} ↦
          (alignedAmplitudeMeanMoments b a z μ r.val).submatrix Subtype.val Subtype.val) := by
  let c (r : Site W ℓ) : ℂ := if r.2 = a then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ)
  have h : alignedScaledRowMoments b a z μ =
      fun r ↦ alignedAmplitudeMeanMoments b a z μ r + coordinateMoment r (c r) :=
    funext (alignedScaledRowMoments_eq_amplitudeMean_add_diagonal b a z μ hb)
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

/-- The number of surviving rows of a block after the shifts are selected. -/
def survivingBlockRows (s : Finset (Site W ℓ)) (k : Fin ℓ) :
    Finset {r : Site W ℓ // r ∉ s} :=
  Finset.univ.filter (fun r ↦ r.val.1 = k)

/-- Row moments after spreading the distinguished mean among all surviving
rows of its block. -/
noncomputable def spreadAlignedMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (s : Finset (Site W ℓ)) (r : {i : Site W ℓ // i ∉ s}) :
    Matrix {i : Site W ℓ // i ∉ s} {i : Site W ℓ // i ∉ s} ℂ :=
  let v (c : {i : Site W ℓ // i ∉ s}) := scaledAlignedMean b a z μ (r.val.1, a) c.val
  (centeredAlignedRowMoment b a z μ r.val).submatrix Subtype.val Subtype.val +
    (((survivingBlockRows s r.val.1).card : ℂ)⁻¹) • Matrix.vecMulVec v (fun c ↦ conj (v c))

/-- Mean spreading applies to each term after the transverse diagonal removal. -/
theorem determinantMoment_spreadAlignedMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1)
    (s : Finset (Site W ℓ)) (hs : s ∈ transverseDiagonalSubsets a) :
    determinantMoment (fun r : {i : Site W ℓ // i ∉ s} ↦
      (alignedAmplitudeMeanMoments b a z μ r.val).submatrix Subtype.val Subtype.val) =
      determinantMoment (spreadAlignedMoments b a z μ s) := by
  let I := {i : Site W ℓ // i ∉ s}
  let block (r : I) := r.val.1
  have hS : ∀ r ∈ s, r.2 ≠ a := (Finset.mem_filter.mp hs).2
  let center (k : Fin ℓ) : I := ⟨(k, a), fun h ↦ hS (k, a) h rfl⟩
  let M (r : I) : Matrix I I ℂ :=
    (centeredAlignedRowMoment b a z μ r.val).submatrix Subtype.val Subtype.val
  let v (k : Fin ℓ) (c : I) := scaledAlignedMean b a z μ (k, a) c.val
  have hM (i j : I) (h : block i = block j) : M i = M j := by
    unfold M
    rw [centeredAlignedRowMoment_eq_of_block_eq b a z μ hμ hb h]
  have h := determinantMoment_spread_blockMeans M block center (fun _ ↦ rfl) hM v
    (fun k c ↦ conj (v k c))
  have hleft : (fun r : I ↦ (alignedAmplitudeMeanMoments b a z μ r.val).submatrix Subtype.val Subtype.val) =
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
      have hmean : scaledAlignedMean b a z μ r.val = scaledAlignedMean b a z μ (block r, a) :=
        congrArg (scaledAlignedMean b a z μ) hrc
      ext c d
      simp only [alignedAmplitudeMeanMoments, ite_eq_left hr, ite_eq_left hr', Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.vecMulVec_apply, M, v, hmean]
    · have hr' : r ≠ center (block r) := fun h ↦ hr (he.mp h)
      simp only [alignedAmplitudeMeanMoments, ite_eq_right hr, ite_eq_right hr', add_zero, M]
  rw [hleft, h]
  rfl

end NHBandPoisson
