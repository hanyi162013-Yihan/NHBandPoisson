module

public import PeriodicBands.GoodPhysicalPast
public import PeriodicBands.FiniteHistoryRestriction
public import PeriodicBands.AllColumnSupportMinors

/-! # Initial support minors persist through every later revealed prefix -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem columnSupport_embedding_surjective {w k : ℕ} (c : Fin k ↪o Fin w) :
    ∃ s : ColumnSupport w k, s.embedding = c := by
  classical
  let S := Finset.univ.image c
  have hCard : S.card = k := by simp [S, Finset.card_image_of_injective _ c.injective]
  refine ⟨⟨S, hCard⟩, ?_⟩
  have hUnique := Finset.orderEmbOfFin_unique' hCard (f := c) (fun i => by simp [S])
  exact hUnique.symm

theorem HasLargeRowMinor.of_row_embedding {m n k : ℕ} {τ : ℝ}
    {A : Matrix (Fin m) (Fin k) ℂ} {B : Matrix (Fin n) (Fin k) ℂ}
    (h : HasLargeRowMinor τ A) (r : Fin m → Fin n) (hr : Function.Injective r)
    (hRows : ∀ i j, B (r i) j = A i j) : HasLargeRowMinor τ B := by
  obtain ⟨c, hc, hDet⟩ := h
  refine ⟨r ∘ c, hr.comp hc, ?_⟩
  have hEq : B.submatrix (r ∘ c) id = A.submatrix c id := by
    ext i j
    exact hRows (c i) j
  rw [hEq]
  exact hDet

theorem initial_history_minor_persists {Ω : Type*} {w m n N k : ℕ} {τ : ℝ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (hmn : m ≤ n) (hn : n ≤ w) (hnN : n ≤ N)
    (x : Fin N → Ω) (c : Fin k ↪o Fin w)
    (hMinor : HasLargeRowMinor τ
      (fun i : Fin m => fun j => row i.val (x (i.castLE (hmn.trans hnN))) (c j))) :
    HasLargeRowMinor τ
      ((paddedHistoryMatrix row n (finiteHistoryPrefix hnN x)).submatrix id c) := by
  apply hMinor.of_row_embedding (fun i => i.castLE (hmn.trans hn)) (Fin.castLE_injective _)
  intro i j
  have hi : i.val < n := lt_of_lt_of_le i.isLt hmn
  simp only [Matrix.submatrix_apply, id_eq, paddedHistoryMatrix, Fin.coe_castLE, hi, dite_true,
    finiteHistoryPrefix]
  rfl

theorem physicalPastNoise_prefix_eq_mask {w n : ℕ} (hn : n ≤ w)
    (θ : ℕ → Fin w → ℝ) (x : Fin w → Fin w → ℝ) :
    physicalPastNoise n θ (finiteHistoryPrefix hn x) = pastRowMask n (physicalPastNoise w θ x) := by
  ext i j
  have hiw := i.isLt
  by_cases hi : i.val < n <;> simp [physicalPastNoise, pastRowMask, finiteHistoryPrefix, hi, hiw]

theorem initial_minors_and_full_energy_give_good_past {w m n : ℕ} (hw : 0 < w)
    (hmn : m ≤ n) (hn : n ≤ w) (δ L : ℝ) (θ : ℕ → Fin w → ℝ)
    (D : Matrix (Fin w) (Fin w) ℂ) (x : Fin w → Fin w → ℝ)
    (hMinors : ∀ s : ColumnSupport w (sparseMinorDimension w),
      HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
        (fun i : Fin m => fun j => physicalOriginalRow (w : ℝ) (θ i.val) (matrixRowSequence D i.val)
          (x (i.castLE (hmn.trans hn))) (s.embedding j)))
    (hEnergy : (∑ i, ∑ j, ‖physicalPastNoise w θ x i j‖ ^ 2) ≤ L * w) :
    finiteHistoryPrefix hn x ∈ GoodPhysicalPast δ L θ D n := by
  refine ⟨?_, ?_⟩
  · intro c
    obtain ⟨s, hs⟩ := columnSupport_embedding_surjective c
    have hMinor := hMinors s
    rw [hs] at hMinor
    exact initial_history_minor_persists _ hmn hn hn x c hMinor
  · rw [physicalPastNoise_prefix_eq_mask hn]
    exact (pastRowMask_energy_le n (physicalPastNoise w θ x)).trans hEnergy

end PeriodicBands
