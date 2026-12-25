module

public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Order.Fin.Tuple
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Sorting any n retained columns in n+d columns gives a perfect matching in the recurrence band -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem strictMono_fin_val_lower {n m : ℕ} (f : Fin n → Fin m) (hf : StrictMono f) (i : Fin n) :
    i.val ≤ (f i).val := by
  have h : ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      have hk0 : k < n := by omega
      have hOld := ih hk0
      have hNext := hf (show (⟨k, hk0⟩ : Fin n) < ⟨k + 1, hk⟩ by change k < k + 1; omega)
      change (f ⟨k, hk0⟩).val < (f ⟨k + 1, hk⟩).val at hNext
      omega
  exact h i.val i.isLt

theorem sorted_band_matching_support {n d : ℕ} (f : Fin n ↪o Fin (n + d)) (i : Fin n) :
    i.val ≤ (f i).val ∧ (f i).val ≤ i.val + d := by
  refine ⟨strictMono_fin_val_lower f f.strictMono i, ?_⟩
  have hRev := strictMono_fin_val_lower (fun j : Fin n => Fin.rev (f (Fin.rev j)))
    ((Fin.rev_strictAnti.comp_strictMono f.strictMono).comp Fin.rev_strictAnti) (Fin.rev i)
  simp only [Fin.rev_rev, Fin.val_rev] at hRev
  have hi := i.isLt
  have hfi := (f i).isLt
  omega

theorem nonnegative_permanent_diagonal_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {q : ℝ} (hq : 0 ≤ q) (hDiag : ∀ i, q ≤ A i i) :
    q ^ n ≤ Matrix.permanent A := by
  have hProd : q ^ n ≤ ∏ i : Fin n, A i i := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin n => q)
        (g := fun i => A i i) (fun i _ => hq) (fun i _ => hDiag i)
  exact hProd.trans (Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin n) => ∏ i, A (σ i) i)
    (fun σ _ => Finset.prod_nonneg (fun i _ => hA _ _)) (Finset.mem_univ (Equiv.refl (Fin n))))

theorem sorted_band_minor_permanent_lower {n d : ℕ}
    (V : Matrix (Fin n) (Fin (n + d)) ℝ) (hV : ∀ i j, 0 ≤ V i j)
    {q : ℝ} (hq : 0 ≤ q)
    (hBand : ∀ i j, i.val ≤ j.val → j.val ≤ i.val + d → q ≤ V i j)
    (S : Set.powersetCard (Fin (n + d)) n) :
    q ^ n ≤ Matrix.permanent (V.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm S)) := by
  apply nonnegative_permanent_diagonal_lower _ (fun i j => hV _ _) hq
  intro i
  have h := sorted_band_matching_support (Set.powersetCard.ofFinEmbEquiv.symm S) i
  exact hBand i _ h.1 h.2

end PeriodicBands
