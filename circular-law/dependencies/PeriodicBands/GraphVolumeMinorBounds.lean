module

public import PeriodicBands.GraphVolumeAddition
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Every actual minor and cofactor is controlled by graph volume -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set Set.powersetCard
open scoped BigOperators Matrix.Norms.Frobenius
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem minor_norm_le_gramVolume {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (s t : powersetCard ι k) : ‖minor k A s t‖ ≤ gramVolume A := by
  have hInner : Complex.normSq (minor k A s t) ≤ ∑ u : powersetCard ι k, Complex.normSq (minor k A s u) :=
    Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ t)
  have hOuter : (∑ u : powersetCard ι k, Complex.normSq (minor k A s u)) ≤ compoundEnergyReal k A := by
    rw [compoundEnergyReal_eq_sum_normSq]
    exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (Finset.mem_univ s)
  have hDegree : compoundEnergyReal k A ≤ gramEnergy A := by
    rw [gramEnergy_eq_sum_compoundEnergyReal]
    exact Finset.single_le_sum (f := fun q => compoundEnergyReal q A)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))
  have hSq : ‖minor k A s t‖ ^ 2 ≤ (gramVolume A) ^ 2 := by
    rw [gramVolume_sq]
    simpa only [Complex.normSq_eq_norm_sq] using (hInner.trans hOuter).trans hDegree
  exact (sq_le_sq₀ (norm_nonneg _) (gramVolume_nonneg A)).mp hSq

theorem ordered_submatrix_det_norm_le_gramVolume {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) {k : ℕ} (hk : k ≤ Fintype.card ι) (r c : Fin k ↪o ι) :
    ‖Matrix.det (A.submatrix r c)‖ ≤ gramVolume A := by
  have h := minor_norm_le_gramVolume A hk (ofFinEmbEquiv r) (ofFinEmbEquiv c)
  simpa only [minor, Equiv.symm_apply_apply] using h

def singletonOrderEmbedding {ι : Type*} [LinearOrder ι] (i : ι) : Fin 1 ↪o ι where
  toFun := fun _ => i
  inj' := fun _ _ _ => Subsingleton.elim _ _
  map_rel_iff' := by
    intro a b
    constructor
    · intro _; exact le_of_eq (Subsingleton.elim a b)
    · intro _; exact le_rfl

theorem singletonOrderEmbedding_apply {ι : Type*} [LinearOrder ι] (i : ι) (j : Fin 1) :
    singletonOrderEmbedding i j = i := rfl

theorem matrix_entry_norm_le_gramVolume {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ gramVolume A := by
  have hk : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have h := ordered_submatrix_det_norm_le_gramVolume A hk (singletonOrderEmbedding i) (singletonOrderEmbedding j)
  simpa only [Matrix.det_fin_one, Matrix.submatrix_apply, singletonOrderEmbedding_apply] using h

theorem adjugate_entry_norm_le_gramVolume {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A.adjugate i j‖ ≤ gramVolume A := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact ordered_submatrix_det_norm_le_gramVolume A (by simp) (Fin.succAboveOrderEmb j) (Fin.succAboveOrderEmb i)

end PeriodicBands
