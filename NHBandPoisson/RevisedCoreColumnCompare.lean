module

public import NHBandPoisson.RevisedCoreColumnEvents

/-! Comparison at one end of the open path, with all the rows outside
that end fixed. The source end has an isometric denominator so that no
regularity event needs to be discarded there. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n N : ℕ} {w : ℂ} {c t : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

def revisedCoreChange (a : Fin n) (T : BandMatrix W n) (w : ℂ) (Y : BandMatrix W n) :=
  directionRefresh a (T,shiftedBandMatrix Y w)

theorem revisedCore_column_compare (hW : 4 ≤ W) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 ≤ t)
    (i : Site W n) (a k : Fin n) (T : BandMatrix W n)
    (hs : DirectionSupported E a T) (hT : T.det ≠ 0) (hpin : T⁻¹ (a,i.2) i ≠ 0)
    (h₀ : ∀ᵐ Y ∂μ, (revisedCoreChange a T 0 Y).det ≠ 0)
    (h₁ : ∀ᵐ Y ∂μ, (revisedCoreChange a T w Y).det ≠ 0)
    (U : Set (BandMatrix W n))
    (hu : ∀ᵐ Y ∂μ, Y ∉ U → a = i.1 ∨
      directionEnergy w (revisedCoreInverseWindow i a (revisedCoreChange a T w Y)) ≤ 1-c) :
    μ {Y | revisedCoreChange a T 0 Y ∈ revisedCoreEndEvent i k t} ≤
      (μ {Y | revisedCoreChange a T w Y ∈ revisedCoreEndEvent i k (revisedCoreLoss N c*t)}
          + μ U) + (revisedCorePrice N + revisedCorePrice N) := by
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
  refine revisedCore_projective_compare hW' (by omega) (by omega) (by omega) hN hc hc' ht
    hZ hM hb' (revisedCoreRead H k) (revisedCoreRead H i.1) _ _ U ?_ ?_ ?_
  · filter_upwards [he₀] with Y hy
    obtain ⟨z,hz,he⟩ := hy
    have hz' : R.shift 0 V = 0 := by simp [DirectionRows.shift]
    change (revisedCoreChange a T 0 Y)⁻¹.col i =
      z • (H *ᵥ directionNull (Z Y + R.shift 0 V)) at he
    rw [hz',add_zero] at he
    exact (revisedCore_read_event _ i k _ H _ z hz he).mp
  · filter_upwards [he₁] with Y hy
    obtain ⟨z,hz,he⟩ := hy
    exact (revisedCore_read_event _ i k _ H _ z hz he).mpr
  · filter_upwards [hu,he₁] with Y hy hy'
    intro hu'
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
