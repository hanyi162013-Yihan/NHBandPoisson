module

public import NHBandPoisson.RevisedCoreBlockGood

/-! First moment of the block ratio under a single row-block change.
The source uses the extra trace argument. At other locations, only
the actual shifted energy enters. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {N : ℕ} {w : ℂ} {c : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

set_option maxHeartbeats 750000 in
theorem revisedCore_block_column_compare (hW : 4 ≤ W) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hp : revisedCorePrice N ≤ ENNReal.ofReal (1/16384))
    (hc : 0 < c) (hc' : c ≤ 1/4)
    (i : Site W n) (a k : Fin n) (T : BandMatrix W n)
    (hs : DirectionSupported E a T) (hT : T.det ≠ 0) (hpin : T⁻¹ (a,i.2) i ≠ 0)
    (h₀ : ∀ᵐ Y ∂μ, (revisedCoreChange a T 0 Y).det ≠ 0)
    (h₁ : ∀ᵐ Y ∂μ, (revisedCoreChange a T w Y).det ≠ 0)
    (hpos : ∀ᵐ Y ∂μ, 0 < Real.sqrt (blockMass ((revisedCoreChange a T w Y)⁻¹.col i) i.1))
    (U : Set (BandMatrix W n))
    (hu : ∀ᵐ Y ∂μ, Y ∉ U → a = i.1 ∨
      directionEnergy w (revisedCoreInverseWindow i a (revisedCoreChange a T w Y)) ≤ 1-c) :
    (∫⁻ Y, ENNReal.ofReal (revisedCoreBlockQuot i k (revisedCoreChange a T 0 Y)) ∂μ) ≤
      ENNReal.ofReal (revisedCoreTransferCost N c) *
        ∫⁻ Y, revisedCorePayment W (fun X ↦ revisedCoreBlockQuot i k
          (revisedCoreChange a T w X)) U Y ∂μ := by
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
  let f (X) := revisedCoreBlockQuot i k (revisedCoreChange a T w X)
  obtain ⟨K,hK,hK',hgood⟩ := revisedCore_block_good hW (by omega) hN hc hc' H a hV hw
    hZ hM hb hE
  have hg := revisedCore_shift_mean hW' (by omega) (by omega) (by omega) hN hp hc (by linarith)
    hZ hM hb' (revisedCoreReadBlock H k) (revisedCoreReadBlock H i.1) U f
  have hf : ∀ᵐ Y ∂μ, let v := directionNull (Z Y+M)
      0 < directionTotal (revisedCoreReadBlock H i.1 *ᵥ v) ∧
      f Y = Real.sqrt (directionTotal (revisedCoreReadBlock H k *ᵥ v)) /
        Real.sqrt (directionTotal (revisedCoreReadBlock H i.1 *ᵥ v)) := by
    filter_upwards [he₁,hpos] with Y hy hy'
    obtain ⟨z,hz,he⟩ := hy
    exact ⟨revisedCore_block_read_pos _ i H _ z he hy',
      revisedCore_block_read_quot _ i k H _ z hz he⟩
  specialize hg hf K hK hK'
  suffices h : 0 < matrixSquareMass (revisedCoreReadBlock H i.1) ∧
      ENNReal.ofReal (Real.sqrt (matrixSquareMass (revisedCoreReadBlock H k)) /
        Real.sqrt (matrixSquareMass (revisedCoreReadBlock H i.1))) ≤
        ENNReal.ofReal (2*revisedCoreShiftCost N c) * ∫⁻ Y, revisedCorePayment W f U Y ∂μ by
    refine revisedCore_compare_shifted_mean hZ h.1 ?_ h.2
    filter_upwards [he₀] with Y hy
    obtain ⟨z,hz,he⟩ := hy
    have hz' : R.shift 0 V = 0 := by simp [DirectionRows.shift]
    change (revisedCoreChange a T 0 Y)⁻¹.col i =
      z • (H *ᵥ directionNull (Z Y + R.shift 0 V)) at he
    rw [hz',add_zero] at he
    exact revisedCore_block_read_quot _ i k H _ z hz he
  apply hg
  filter_upwards [hu,he₁] with Y hy hy'
  intro hk hu'
  let v := directionNull (Z Y+M)
  rcases hy hu' with he|he
  · rw [← he]
    exact hgood Y hk
  · obtain ⟨z,hz,hz'⟩ := hy'
    rw [revisedCoreChange,revisedCore_read_window _ i a H v z hz',directionEnergy_smul w z hz] at he
    exact Or.inl ((hE v).trans he)

end NHBandPoisson

