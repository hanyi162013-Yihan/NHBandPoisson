module

public import NHBandPoisson.SchurFlagRingCyclicSupport
public import NHBandPoisson.SchurFlagCyclicAdjugate
public import NHBandPoisson.SchurFlagInvariantRank

/-! The selected first entries in every block see every ordered
eigenspace of fixed rank, almost surely under the Gaussian ring law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W L n k : ℕ}

theorem det_schurRingCyclicAdjugateMinor_ne_zero
    (h : L * W = n+1) (hW : 0 < W) (hk : k ≤ W) (b : Fin L) (e : Fin k ↪ Fin (n+1)) :
    (schurFlagAdjugateMinor (schurCyclicShift n) (Fin.last n)
      (schurRingPivotBlock h hk b) (schurCyclicRoot n ∘ e)).det ≠ 0 := by
  let z := schurCyclicRoot n
  have hi := schurCyclicRoot_injective n
  have hp := schurCyclicRoot_pow n
  let s := schurRingSiteIndex h (b,⟨0,hW⟩)
  have hw : W ≤ n+1 := by
    have hL : 1 ≤ L := Nat.zero_lt_of_lt b.isLt
    rw [← h]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right W hL
  have hkn := hk.trans hw
  choose c hcn hc using fun j ↦ schurCyclicShift_adjugate_last_column z hp hi j
  have he :
      schurFlagAdjugateMinor (schurCyclicShift n) (Fin.last n)
          (schurRingPivotBlock h hk b) (z ∘ e) =
        schurCyclicConsecutiveMinor s hkn (z ∘ e) *
          Matrix.diagonal (c ∘ e) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (z (e j) • 1 - schurCyclicShift n).adjugate (schurRingPivotBlock h hk b i) (Fin.last n) =
      z (e j) ^ (s + Fin.castLE hkn i).val * c (e j)
    rw [hc, schurRingPivotBlock_is_consecutive h hk hW b i hkn]
  change (schurFlagAdjugateMinor _ _ _ (z ∘ e)).det ≠ 0
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (det_schurCyclicConsecutiveMinor_ne_zero s hkn (z ∘ e)
    (fun j ↦ hp (e j)) (hi.comp e.injective))
    (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hcn (e j)))

/-- For every ordering of the spectrum and every ordered subset, the
selected adjugate-column minor is invertible in each block almost surely. -/
theorem ae_ringSchurAdjugateMinors_ne_zero
    (h : L * W = n+1) (hW : 0 < W) (hk : k ≤ W) :
    ∀ᵐ A ∂matrixLaw W L, ∀ z : Fin (n+1) → ℂ,
      let Q := A.submatrix (schurRingSiteIndex h).symm (schurRingSiteIndex h).symm
      Finset.univ.val.map z = Q.charpoly.roots →
        ∀ (b : Fin L) (e : Fin k ↪ Fin (n+1)),
          (schurFlagAdjugateMinor Q (Fin.last n) (schurRingPivotBlock h hk b) (z ∘ e)).det ≠ 0 := by
  let E := schurRingSiteIndex h
  let M := (symbolicBandMatrix W L).submatrix E.symm E.symm
  have hMap (x : DirectedEntry W L → ℂ) :
      M.map (MvPolynomial.eval x) = (assemble x).submatrix E.symm E.symm := by
    have he := symbolicBandMatrix_map_eval x
    apply Matrix.ext
    intro i j
    exact congrArg (fun A : BandMatrix W L ↦ A (E.symm i) (E.symm j)) he
  let x₀ := schurRingCyclicWitness h
  let z₀ := schurCyclicRoot n
  have hx₀ : M.map (MvPolynomial.eval x₀) = schurCyclicShift n :=
    (hMap x₀).trans (assemble_schurRingCyclicWitness h)
  have hz₀ : Finset.univ.val.map z₀ = (M.map (MvPolynomial.eval x₀)).charpoly.roots := by
    rw [hx₀]
    exact (schurCyclicShift_roots_eq z₀ (schurCyclicRoot_pow n) (schurCyclicRoot_injective n)).symm
  have hWit (b : Fin L) (e : Fin k ↪ Fin (n+1)) :
      (schurFlagAdjugateMinor (M.map (MvPolynomial.eval x₀)) (Fin.last n)
        (schurRingPivotBlock h hk b) (z₀ ∘ e)).det ≠ 0 := by
    rw [hx₀]
    exact det_schurRingCyclicAdjugateMinor_ne_zero h hW hk b e
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  have hAE := ae_schurFlagAdjugateMinors_ne_zero M (Fin.last n) (schurRingPivotBlock h hk)
    (entryLaw W) x₀ z₀ hz₀ hWit
  rw [matrixLaw,(measurableEmbedding_assemble W L).ae_map_iff]
  filter_upwards [hAE] with x hx
  rwa [hMap] at hx

/-- All prefix ranks through the block width hold on the same full-measure set. -/
theorem ae_ringSchurAdjugateMinors_ne_zero_allRanks
    (h : L * W = n+1) (hW : 0 < W) :
    ∀ᵐ A ∂matrixLaw W L, ∀ (k : ℕ) (hk : k ≤ W), ∀ z : Fin (n+1) → ℂ,
      let Q := A.submatrix (schurRingSiteIndex h).symm (schurRingSiteIndex h).symm
      Finset.univ.val.map z = Q.charpoly.roots →
        ∀ (b : Fin L) (e : Fin k ↪ Fin (n+1)),
          (schurFlagAdjugateMinor Q (Fin.last n) (schurRingPivotBlock h hk b) (z ∘ e)).det ≠ 0 := by
  refine ae_all_iff.mpr (fun j ↦ ?_)
  by_cases hj : j ≤ W
  · filter_upwards [ae_ringSchurAdjugateMinors_ne_zero h hW hj] with A hA _
    exact hA
  · exact Filter.Eventually.of_forall (fun A hj' ↦ (hj hj').elim)

set_option maxHeartbeats 1500000 in
/-- In any full-rank Schur representative of the sampled spectrum,
the fixed k columns from each row's own block are valid pivots. -/
theorem ae_ringSchurFrameMinors_ne_zero
    (h : L * W = n+1) (hW : 0 < W) (hk : k ≤ W) :
    ∀ᵐ X ∂matrixLaw W L,
      let Q := X.submatrix (schurRingSiteIndex h).symm (schurRingSiteIndex h).symm
      ∀ (z : Fin (n+1) → ℂ), Function.Injective z →
        Finset.univ.val.map z = Q.charpoly.roots →
        ∀ (e : Fin k ↪ Fin (n+1)) (V : Matrix (Fin (n+1)) (Fin k) ℂ),
          Function.Injective V.mulVec →
          ∀ (A : Matrix (Fin k) (Fin k) ℂ), A.IsUpperTriangular →
            (∀ j, A j j = z (e j)) → Q * V = V * A →
              ∀ b : Fin L, (V.submatrix (schurRingPivotBlock h hk b) id).det ≠ 0 := by
  filter_upwards [ae_charpoly_separable (ℓ := L) hW,
    ae_ringSchurAdjugateMinors_ne_zero h hW hk] with X hS hMinor
  let E := schurRingSiteIndex h
  intro Q
  have qS : Q.charpoly.Separable := (Matrix.charpoly_reindex E X).symm ▸ hS
  intro z hI hZ e V hV A hA hDiag hInv b
  have hRoot (j : Fin k) : Q.charpoly.IsRoot (z (e j)) := by
    apply (Polynomial.mem_roots Q.charpoly_monic.ne_zero).mp
    rw [← hZ]
    exact Multiset.mem_map.mpr ⟨e j,by simp,rfl⟩
  exact det_schurFlagFrame_minor_ne_zero Q qS (Fin.last n) (z ∘ e) hRoot
    (hI.comp e.injective) V hV A hA hDiag hInv (schurRingPivotBlock h hk b) (hMinor z hZ b e)

end NHBandPoisson
