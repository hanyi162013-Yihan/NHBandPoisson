module

public import NHBandPoisson.SchurFlagGaussianColumnProduct
public import NHBandPoisson.SchurFlagHaarChart

/-! Product coordinates for the affine flag and its triangular columns. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "E" => SchurFlagChartCoordinates k m
local notation "F" => SchurFlagFrameCoords k m
local notation "P" => SchurFlagPrefixColumns k

def schurFlagPrefixEquiv (j : Fin k) : Fin (j.val+1) ≃ {i : Fin k // i ≤ j} where
  toFun i := ⟨flagPrefixIndex j i, Nat.le_of_lt_succ i.isLt⟩
  invFun i := ⟨i.val.val,Nat.lt_succ_of_le i.property⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

def schurFlagPrefixEntryEquiv (k : ℕ) : (Σ j : Fin k, Fin (j.val+1)) ≃ FlagUpperEntry k :=
  Equiv.sigmaCongrRight schurFlagPrefixEquiv

def schurFlagFrameColumnSplit (k m : ℕ) :
    SchurFlagChartCoordinates k m ≃ᵐ SchurFlagFrameCoords k m × SchurFlagPrefixColumns k :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : SchurFlagChartIndex k m ↦ ℂ)).trans
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.piCongrLeft (fun _ : Σ j : Fin k, Fin (j.val+1) ↦ ℂ) (schurFlagPrefixEntryEquiv k).symm).trans
        (MeasurableEquiv.piCurry (fun (j : Fin k) (_ : Fin (j.val + 1)) ↦ ℂ))))

theorem volume_preserving_schurFlagFrameColumnSplit :
    MeasurePreserving (schurFlagFrameColumnSplit k m) volume volume := by
  let h := volume_measurePreserving_sumPiEquivProdPi (fun _ : SchurFlagChartIndex k m ↦ ℂ)
  let h₁ := volume_measurePreserving_piCongrLeft (fun _ : Σ j : Fin k, Fin (j.val+1) ↦ ℂ) (schurFlagPrefixEntryEquiv k).symm
  let h₂ := measurePreserving_piCurry (fun (j : Fin k) (_ : Fin (j.val + 1)) ↦ (volume : Measure ℂ))
  exact ((MeasurePreserving.id (volume : Measure F)).prod (h₂.comp h₁)).comp h

@[simp] theorem schurFlagFrameColumnSplit_fst (x : E) :
    (schurFlagFrameColumnSplit k m x).1 = schurFlagFrameCoords x := rfl

theorem schurFlagFrameColumnSplit_snd_apply (x : E) (j : Fin k) (a : Fin (j.val+1)) :
    (schurFlagFrameColumnSplit k m x).2 j a = x (.inr ⟨j,schurFlagPrefixEquiv j a⟩) := by
  let I := Σ j : Fin k, Fin (j.val+1)
  let e := schurFlagPrefixEntryEquiv k
  let Q : FlagUpperEntry k → ℂ := x ∘ Sum.inr
  change MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) e.symm Q (⟨j,a⟩ : I) = _
  exact piCongrLeft_complex_apply e Q ⟨j,a⟩

theorem schurFlagUpperDirection_split (x : E) :
    schurFlagUpperDirection k m x = schurFlagPrefixUpper (schurFlagFrameColumnSplit k m x).2 := by
  ext i j
  by_cases h : i ≤ j
  · rw [show schurFlagUpperDirection k m x i j = x (.inr ⟨j,i,h⟩) from
      schurFlagUpperDirection_apply_upper x ⟨j,i,h⟩]
    change _ = (if h : i ≤ j then (schurFlagFrameColumnSplit k m x).2 j
      ⟨i.val,Nat.lt_succ_of_le h⟩ else 0)
    rw [dite_eq_left h,schurFlagFrameColumnSplit_snd_apply]
    rfl
  · have h₀ := lt_of_not_ge h
    rw [schurFlagUpperDirection_isUpperTriangular x h₀,schurFlagPrefixUpper_isUpperTriangular _ h₀]

def schurFlagFrameOfCoords (f : F) : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ :=
  schurFlagLocalFrame (Sum.elim f 0)

theorem schurFlagLocalFrame_eq_ofCoords (x : E) :
    schurFlagLocalFrame x = schurFlagFrameOfCoords (schurFlagFrameCoords x) := by
  ext (i|i) j
  · by_cases hij : i ≤ j
    · have h₁ := schurFlagLowerDirection_apply_of_le x hij
      have h₂ := schurFlagLowerDirection_apply_of_le (Sum.elim (schurFlagFrameCoords x) 0) hij
      change (1+schurFlagLowerDirection k m x) i j =
        (1+schurFlagLowerDirection k m (Sum.elim (schurFlagFrameCoords x) 0)) i j
      rw [Matrix.add_apply,Matrix.add_apply,h₁,h₂]
    · let p : FlagLowerEntry k := ⟨j,i,lt_of_not_ge hij⟩
      change (1+schurFlagLowerDirection k m x) p.2.val p.1 =
        (1+schurFlagLowerDirection k m (Sum.elim (schurFlagFrameCoords x) 0)) p.2.val p.1
      rw [Matrix.add_apply,Matrix.add_apply,schurFlagLowerDirection_apply_lower,
        schurFlagLowerDirection_apply_lower]
      rfl
  · change schurFlagComplementDirection k m x i j =
      schurFlagComplementDirection k m (Sum.elim (schurFlagFrameCoords x) 0) i j
    rw [schurFlagComplementDirection_apply,schurFlagComplementDirection_apply]
    rfl

theorem continuous_schurFlagFrameOfCoords : Continuous (schurFlagFrameOfCoords (k := k) (m := m)) :=
  continuous_schurFlagLocalFrame.comp (continuous_pi (fun a ↦ by
    rcases a with a|a
    · exact continuous_apply a
    · exact continuous_const))

theorem ae_schurFlagPrefixUpper_det_ne_zero :
    ∀ᵐ t ∂(volume : Measure P), (schurFlagPrefixUpper t).det ≠ 0 := by
  have h (j : Fin k) : ∀ᵐ t ∂(volume : Measure P), t j (Fin.last j.val) ≠ 0 := by
    have hj : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
    have h₁ := (quasiMeasurePreserving_eval (fun _ : Fin (j.val+1) ↦ (volume : Measure ℂ))
      (Fin.last j.val)).ae hj
    exact (quasiMeasurePreserving_eval (fun j : Fin k ↦ (volume : Measure (Fin (j.val+1) → ℂ))) j).ae h₁
  filter_upwards [ae_all_iff.mpr h] with t ht
  exact (schurFlagPrefixUpper_isUpperTriangular t).det_ne_zero_iff.mpr
    (fun j ↦ by change schurFlagPrefixUpper t j j ≠ 0; rw [schurFlagPrefixUpper_diag]; exact ht j)

end NHBandPoisson
