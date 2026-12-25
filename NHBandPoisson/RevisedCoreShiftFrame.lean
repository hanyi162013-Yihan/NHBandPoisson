module

public import NHBandPoisson.RevisedCoreShiftWindow

/-! The centered and shifted columns can be read in the same frame.
The first comparison is exact at the source. Only the change at the
opposite end needs to use the extra moment on the exceptional set. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {N : ℕ} {w : ℂ} {c : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

set_option maxHeartbeats 750000 in
theorem revisedCore_shift_column_frame (hW : 4 ≤ W) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hp : revisedCorePrice N ≤ ENNReal.ofReal (1/16384))
    (hc : 0 < c) (hc' : c ≤ 1)
    (i : Site W n) (a k : Fin n) (T : BandMatrix W n)
    (hs : DirectionSupported E a T) (hT : T.det ≠ 0) (hpin : T⁻¹ (a,i.2) i ≠ 0)
    (h₀ : ∀ᵐ Y ∂μ, (revisedCoreChange a T 0 Y).det ≠ 0)
    (h₁ : ∀ᵐ Y ∂μ, (revisedCoreChange a T w Y).det ≠ 0)
    (hpos : ∀ᵐ Y ∂μ, 0 < ‖revisedCoreInverseWindow i i.1 (revisedCoreChange a T w Y)‖)
    (U : Set (BandMatrix W n))
    (hu : ∀ᵐ Y ∂μ, Y ∉ U → a = i.1 ∨
      directionEnergy w (revisedCoreInverseWindow i a (revisedCoreChange a T w Y)) ≤ 1-c) :
    ∃ (d : ℕ) (p : Fin d) (Z : BandMatrix W n → DirectionArray p)
      (A : Matrix (RevisedCoreIndex W k) (Fin d) ℂ)
      (B : Matrix (RevisedCoreIndex W i.1) (Fin d) ℂ),
      MeasurePreserving Z μ (directionArrayLaw p) ∧ 0 < matrixSquareMass B ∧
      (∀ᵐ Y ∂μ, revisedCoreWindowQuot i k (revisedCoreChange a T 0 Y) =
        Real.sqrt (directionTotal (A *ᵥ directionNull (Z Y))) /
          Real.sqrt (directionTotal (B *ᵥ directionNull (Z Y)))) ∧
      ENNReal.ofReal (Real.sqrt (matrixSquareMass A) / Real.sqrt (matrixSquareMass B)) ≤
        ENNReal.ofReal (2*revisedCoreShiftCost N c) * ∫⁻ Y, revisedCorePayment W
          (fun X ↦ revisedCoreWindowQuot i k (revisedCoreChange a T w X)) U Y ∂μ := by
  have hW' : 0 < W := by omega
  obtain ⟨m,hm,p,⟨R⟩⟩ := exists_directionRows i a
  have hm' := R.revisedCore_card
  obtain ⟨H,b,hV,hb,hM,hE,hspan⟩ :=
    R.revisedCore_frame T hT w (R.generator_injective E T hs hT hpin)
  let V := revisedCoreRead H a
  let Z := R.noise E V
  let M := R.shift w V
  have hZ := DirectionRows.noise_law R.entry_open hW' V hV
  have hb' : ∀ j, b j ∈ Icc (0:ℝ) 3 :=
    fun j ↦ ⟨hb j,revisedCore_spectrum_bound hw b V hE j⟩
  have he₀ := R.revisedCore_column T 0 H hV hspan hW' h₀
  have he₁ := R.revisedCore_column T w H hV hspan hW' h₁
  let f (X) := revisedCoreWindowQuot i k (revisedCoreChange a T w X)
  have hg := revisedCore_shift_mean hW' (by omega) (by omega) (by omega) hN hp hc hc'
    hZ hM hb' (revisedCoreRead H k) (revisedCoreRead H i.1) U f
  refine ⟨m+1,p,Z,revisedCoreRead H k,revisedCoreRead H i.1,hZ,?_⟩
  suffices g : 0 < matrixSquareMass (revisedCoreRead H i.1) ∧
      ENNReal.ofReal (Real.sqrt (matrixSquareMass (revisedCoreRead H k)) /
        Real.sqrt (matrixSquareMass (revisedCoreRead H i.1))) ≤
        ENNReal.ofReal (2*revisedCoreShiftCost N c) * ∫⁻ Y, revisedCorePayment W f U Y ∂μ by
    refine ⟨g.1,?_,g.2⟩
    filter_upwards [he₀] with Y hy
    obtain ⟨z,hz,he⟩ := hy
    have hz' : R.shift 0 V = 0 := by simp [DirectionRows.shift]
    change (revisedCoreChange a T 0 Y)⁻¹.col i =
      z • (H *ᵥ directionNull (Z Y + R.shift 0 V)) at he
    rw [hz',add_zero] at he
    exact revisedCore_window_read_quot _ i k H _ z hz he
  refine hg ?_ ∅ MeasurableSet.empty (by simp) ?_
  · filter_upwards [he₁,hpos] with Y hy hy'
    obtain ⟨z,hz,he⟩ := hy
    exact ⟨revisedCore_window_read_pos _ i H _ z he hy',
      revisedCore_window_read_quot _ i k H _ z hz he⟩
  · filter_upwards [hu,he₁] with Y hy hy'
    intro _ hu'
    let v := directionNull (Z Y+M)
    rcases hy hu' with he|he
    · right
      rw [← he,directionTotal_frame V hV,revisedCore_frame_mass V hV]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold directionTotal; positivity)
      have h : (W:ℝ) ≤ m+1 := by exact_mod_cast (by omega : W ≤ m+1)
      nlinarith [revisedCoreHigh_ge hN hc hc',Nat.cast_nonneg (α:=ℝ) m]
    · obtain ⟨z,hz,hz'⟩ := hy'
      rw [revisedCoreChange,revisedCore_read_window _ i a H v z hz',directionEnergy_smul w z hz] at he
      exact Or.inl ((hE v).trans he)

end NHBandPoisson

