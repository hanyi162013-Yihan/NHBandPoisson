module

public import PeriodicBands.VariableLabelSelection
public import PeriodicBands.OriginalVariableOutside
public import PeriodicBands.AmbientBlockNormalization

/-! # The assembled block matrix equals the flat original-entry matrix

Outside noise weights vanish on the fresh diagonal blocks. The flat
matrix uses one original selected label per entry and the prescribed
deterministic mean, all normalized by the same total dimension M.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

def ambientWeightedMatrix {ι κ : Type*} (M : ℕ) (K x : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  fun i j => ((K i j * x i j / Real.sqrt M : ℝ) : ℂ)

def variableFlatWeights {ι : Type*} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix ι ι ℝ) :
    (r : ℕ) → (VariableBlockIndex v r ↪ ι) → Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℝ
  | 0, _ => 0
  | r + 1, e => Matrix.fromBlocks
      (variableFlatWeights v θ η r (Function.Embedding.inl.trans e))
      (fun i j => η (e (Sum.inl i)) (e (Sum.inr j)))
      (fun i j => η (e (Sum.inr i)) (e (Sum.inl j))) (θ r)

def VariableDiagonalWeightsZero {ι : Type*} (v : ℕ → ℕ) (η : Matrix ι ι ℝ) :
    (r : ℕ) → (VariableBlockIndex v r ↪ ι) → Prop
  | 0, _ => True
  | r + 1, e => VariableDiagonalWeightsZero v η r (Function.Embedding.inl.trans e) ∧
      ∀ i j : Fin (v r), η (e (Sum.inr i)) (e (Sum.inr j)) = 0

def variableRawOutsideData {ι : Type*} (M : ℕ) (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (η : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (x : Matrix ι ι ℝ) : VariableBlockOutsideData v r :=
  variableOutsideDataOfMatrix v r ((ambientWeightedMatrix M η x + D).submatrix e e)

theorem originalVariableOutside_eq_raw (M : ℕ) (v : ℕ → ℕ) (r : ℕ)
    (hDim : variableBlockDimension v r = M) (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) :
    originalVariableOutside v r M hDim η D = variableRawOutsideData M v r
      (variableBlockIndexEquivFin v r M hDim).toEmbedding η D := rfl

theorem ambient_variable_matrix_flat_identity {ι : Type*} (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : VariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k) (z : VariableBlockSamples (ι → ι → ℝ) v r) :
    ambientNormalizedVariableMatrix M v θ r (variableRawOutsideData M v r e η D) z =
      ambientWeightedMatrix M (variableFlatWeights v θ η r e) (variableFlatLabels v r e z) + D.submatrix e e := by
  induction r with
  | zero => ext i j; exact Fin.elim0 i
  | succ r ih =>
      rw [ambientNormalizedVariableMatrix_succ M v θ r hM (hPos r (by omega))]
      ext i j
      cases i with
      | inl i =>
          cases j with
          | inl j =>
              exact congrArg (fun A => A i j)
                (ih (Function.Embedding.inl.trans e) hZero.1 (fun k hk => hPos k (by omega)) z.1)
          | inr j =>
              change ((η (e (Sum.inl i)) (e (Sum.inr j)) *
                  variableOutside v r z.1 (e (Sum.inl i)) (e (Sum.inr j)) / Real.sqrt M : ℝ) : ℂ) +
                    D (e (Sum.inl i)) (e (Sum.inr j)) =
                ((η (e (Sum.inl i)) (e (Sum.inr j)) *
                  variableFlatLabels v (r + 1) e z (Sum.inl i) (Sum.inr j) / Real.sqrt M : ℝ) : ℂ) +
                    D (e (Sum.inl i)) (e (Sum.inr j))
              rw [variableFlatLabels_succ_inl_inr]
      | inr i =>
          cases j with
          | inl j =>
              change ((η (e (Sum.inr i)) (e (Sum.inl j)) *
                  variableOutside v r z.1 (e (Sum.inr i)) (e (Sum.inl j)) / Real.sqrt M : ℝ) : ℂ) +
                    D (e (Sum.inr i)) (e (Sum.inl j)) =
                ((η (e (Sum.inr i)) (e (Sum.inl j)) *
                  variableFlatLabels v (r + 1) e z (Sum.inr i) (Sum.inl j) / Real.sqrt M : ℝ) : ℂ) +
                    D (e (Sum.inr i)) (e (Sum.inl j))
              rw [variableFlatLabels_succ_inr_inl]
          | inr j =>
              change ((θ r i j * z.2 i j / Real.sqrt M : ℝ) : ℂ) +
                (((η (e (Sum.inr i)) (e (Sum.inr j)) *
                  variableOutside v r z.1 (e (Sum.inr i)) (e (Sum.inr j)) / Real.sqrt M : ℝ) : ℂ) +
                    D (e (Sum.inr i)) (e (Sum.inr j))) =
                ((θ r i j * z.2 i j / Real.sqrt M : ℝ) : ℂ) + D (e (Sum.inr i)) (e (Sum.inr j))
              rw [hZero.2 i j]
              simp only [zero_mul, zero_div, Complex.ofReal_zero, zero_add]

theorem variableOutsideDataOfMatrix_fromBlocks (v : ℕ → ℕ) (r : ℕ)
    (A : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ)
    (B : Matrix (VariableBlockIndex v r) (Fin (v r)) ℂ)
    (C : Matrix (Fin (v r)) (VariableBlockIndex v r) ℂ) (D : Matrix (Fin (v r)) (Fin (v r)) ℂ) :
    variableOutsideDataOfMatrix v (r + 1) (Matrix.fromBlocks A B C D) =
      (variableOutsideDataOfMatrix v r A, B, C, D) := rfl

theorem variableOriginalMatrix_cross_energy {Ω : Type*} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (z : VariableBlockSamples Ω v r) :
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r (variableOriginalMatrix v θ r off z)) =
      variableCrossEnergy v r (off (variableOutside v r z)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [variableOriginalMatrix_succ, variableOutsideDataOfMatrix_fromBlocks]
      change variableCrossEnergy v r
          (variableOutsideDataOfMatrix v r (variableOriginalMatrix v θ r (fun x => (off x).1) z.1)) + _ + _ = _
      rw [ih (fun x => (off x).1) z.1]
      rfl

end PeriodicBands
