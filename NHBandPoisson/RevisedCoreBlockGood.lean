module

public import NHBandPoisson.RevisedCoreShiftCompare
public import NHBandPoisson.RevisedCoreReadBlockFrame
public import NHBandPoisson.RevisedCoreSourceEnergy

/-! The denominator can be restricted to one block at the source.
When its squared Hilbert–Schmidt norm is large, contraction suffices.
Otherwise the trace of the shift is small and a Markov bound applies.
This exceptional set is discarded before the conditional averaging. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {m N : ℕ} {p : Fin (m+1)} {c : ℝ} {w : ℂ}

theorem revisedCore_block_high (hN : 0 < N) (hc : 0<c) (hc' : c ≤ 1/4) :
    384 ≤ revisedCoreHigh N c := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h : 128 ≤ directionBound c := by
    rw [directionBound,le_div_iff₀ (by positivity)]
    nlinarith
  unfold revisedCoreHigh
  nlinarith

theorem revisedCore_block_good {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (hW : 4 ≤ W) (hm : W ≤ (m+1)+1) (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1/4)
    (H : Matrix (Site W n) (Fin (m+1)) ℂ) (a : Fin n)
    (hv : (revisedCoreRead H a)ᴴ * revisedCoreRead H a = 1) (hw : ‖w‖^2 ≤ 1)
    {Z : Ω → DirectionArray p} (hZ : MeasurePreserving Z ν (directionArrayLaw p))
    {M : DirectionArray p} {b : Fin (m+1) → ℝ} (hs : DirectionSpectrum W M b)
    (hb : ∀ j, 0 ≤ b j)
    (hE : ∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (revisedCoreRead H a *ᵥ v))) :
    ∃ K : Set Ω, MeasurableSet K ∧ ν K ≤ ENNReal.ofReal (1/4) ∧
      ∀ x, x ∉ K → let v := directionNull (Z x+M)
        directionAverage b v ≤ 1-c ∨ W * directionTotal (revisedCoreReadBlock H a *ᵥ v) ≤
          revisedCoreHigh N c * matrixSquareMass (revisedCoreReadBlock H a) * directionTotal v := by
  by_cases ht : ∑ j, b j ≤ (W:ℝ)/128
  · let U := {v | 1/2 < directionAverage b v}
    have hU : MeasurableSet U := measurableSet_lt measurable_const (measurable_directionAverage b)
    have hV : Measurable (fun T ↦ directionNull (T+M)) :=
      (measurable_directionNull _).comp (continuous_id.add continuous_const).measurable
    refine ⟨{x | directionNull (Z x+M) ∈ U},hZ.measurable (hV hU),?_,?_⟩
    · rw [revisedCoreNull_preserving hZ M hU]
      exact hs.revisedCore_energy_markov hb hm hW ht
    · intro x hx
      exact Or.inl ((le_of_not_gt (show ¬ 1/2 < directionAverage b (directionNull (Z x+M)) from hx)).trans
        (by linarith))
  · refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
    intro x _
    right
    let v := directionNull (Z x+M)
    refine (mul_le_mul_of_nonneg_left (revisedCore_block_contraction H a hv v)
      (Nat.cast_nonneg W)).trans ?_
    have h := revisedCore_block_spectrum_sum H a hv hw b hE
    have hh := mul_le_mul_of_nonneg_right (revisedCore_block_high hN hc hc')
      (matrixSquareMass_nonneg (revisedCoreReadBlock H a))
    exact mul_le_mul_of_nonneg_right (by linarith) (directionTotal_pos_point _).le

end NHBandPoisson

