module

public import PeriodicBands.VariableFlatBlockAlgebra

public import PeriodicBands.ComplexVariableLabelSelection
public import PeriodicBands.OriginalVariableOutside
public import PeriodicBands.ComplexAmbientVariableMatrix

/-! # The assembled block matrix equals the flat original-entry matrix

Outside noise weights vanish on the fresh diagonal blocks. The flat
matrix uses one original selected label per entry and the prescribed
deterministic mean, all normalized by the same total dimension M.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

def ambientComplexWeightedMatrix {ι κ : Type*} (M : ℕ) (K x : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j => ((K i j * x i j / Real.sqrt M : ℂ) : ℂ)

def complexVariableFlatWeights {ι : Type*} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix ι ι ℂ) :
    (r : ℕ) → (VariableBlockIndex v r ↪ ι) → Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ
  | 0, _ => 0
  | r + 1, e => Matrix.fromBlocks
      (complexVariableFlatWeights v θ η r (Function.Embedding.inl.trans e))
      (fun i j => η (e (Sum.inl i)) (e (Sum.inr j)))
      (fun i j => η (e (Sum.inr i)) (e (Sum.inl j))) (θ r)

def ComplexVariableDiagonalWeightsZero {ι : Type*} (v : ℕ → ℕ) (η : Matrix ι ι ℂ) :
    (r : ℕ) → (VariableBlockIndex v r ↪ ι) → Prop
  | 0, _ => True
  | r + 1, e => ComplexVariableDiagonalWeightsZero v η r (Function.Embedding.inl.trans e) ∧
      ∀ i j : Fin (v r), η (e (Sum.inr i)) (e (Sum.inr j)) = 0

def complexVariableRawOutsideData {ι : Type*} (M : ℕ) (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (η : Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (x : Matrix ι ι ℂ) : VariableBlockOutsideData v r :=
  variableOutsideDataOfMatrix v r ((ambientComplexWeightedMatrix M η x + D).submatrix e e)

theorem ambient_complex_variable_matrix_flat_identity {ι : Type*} (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : ComplexVariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k) (z : ComplexVariableBlockSamples (ι → ι → ℂ) v r) :
    complexAmbientVariableMatrix M v θ r (complexVariableRawOutsideData M v r e η D) z =
      ambientComplexWeightedMatrix M (complexVariableFlatWeights v θ η r e) (complexVariableFlatLabels v r e z) + D.submatrix e e := by
  induction r with
  | zero => ext i j; exact Fin.elim0 i
  | succ r ih =>
      rw [complexAmbientVariableMatrix_succ M v θ r hM (hPos r (by omega))]
      ext i j
      cases i with
      | inl i =>
          cases j with
          | inl j =>
              exact congrArg (fun A => A i j)
                (ih (Function.Embedding.inl.trans e) hZero.1 (fun k hk => hPos k (by omega)) z.1)
          | inr j =>
              change ((η (e (Sum.inl i)) (e (Sum.inr j)) *
                  complexVariableOutside v r z.1 (e (Sum.inl i)) (e (Sum.inr j)) / Real.sqrt M : ℂ) : ℂ) +
                    D (e (Sum.inl i)) (e (Sum.inr j)) =
                ((η (e (Sum.inl i)) (e (Sum.inr j)) *
                  complexVariableFlatLabels v (r + 1) e z (Sum.inl i) (Sum.inr j) / Real.sqrt M : ℂ) : ℂ) +
                    D (e (Sum.inl i)) (e (Sum.inr j))
              rw [complexVariableFlatLabels_succ_inl_inr]
      | inr i =>
          cases j with
          | inl j =>
              change ((η (e (Sum.inr i)) (e (Sum.inl j)) *
                  complexVariableOutside v r z.1 (e (Sum.inr i)) (e (Sum.inl j)) / Real.sqrt M : ℂ) : ℂ) +
                    D (e (Sum.inr i)) (e (Sum.inl j)) =
                ((η (e (Sum.inr i)) (e (Sum.inl j)) *
                  complexVariableFlatLabels v (r + 1) e z (Sum.inr i) (Sum.inl j) / Real.sqrt M : ℂ) : ℂ) +
                    D (e (Sum.inr i)) (e (Sum.inl j))
              rw [complexVariableFlatLabels_succ_inr_inl]
          | inr j =>
              change ((θ r i j * z.2 i j / Real.sqrt M : ℂ) : ℂ) +
                (((η (e (Sum.inr i)) (e (Sum.inr j)) *
                  complexVariableOutside v r z.1 (e (Sum.inr i)) (e (Sum.inr j)) / Real.sqrt M : ℂ) : ℂ) +
                    D (e (Sum.inr i)) (e (Sum.inr j))) =
                ((θ r i j * z.2 i j / Real.sqrt M : ℂ) : ℂ) + D (e (Sum.inr i)) (e (Sum.inr j))
              rw [hZero.2 i j]
              simp only [zero_mul, zero_div, Complex.ofReal_zero, zero_add]

end PeriodicBands
