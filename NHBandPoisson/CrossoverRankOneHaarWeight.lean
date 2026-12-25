module

public import NHBandPoisson.SchurFlagHaarIntensityDensity

/-! The rank-one Haar regression density as a measurable function
of the frame and spectral source. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "P" => FlagLowerEntry 1 → ℂ

theorem isEmpty_flagLowerEntry_one : IsEmpty (FlagLowerEntry 1) :=
  ⟨fun p ↦ (ne_of_lt p.2.property) (Subsingleton.elim _ _)⟩

def crossoverRankOneHaarProfileWeight (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ)
    (u : ComplexUnitary R) : ℝ≥0∞ :=
  schurFlagHaarDividedWeight (schurFlagReindexedRingSupport d) q (6*(((1+k:ℕ):ℝ≥0)))⁻¹ u
    (fun _ ↦ a) 0

set_option maxHeartbeats 500000 in
theorem measurable_crossoverRankOneHaarWeight_source
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) :
    Measurable (fun p : ComplexUnitary R × ℂ ↦ crossoverRankOneHaarProfileWeight d q p.2 p.1) := by
  let : IsEmpty (FlagLowerEntry 1) := isEmpty_flagLowerEntry_one
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  have hz : Measurable (fun p : ComplexUnitary R × ℂ ↦ (fun _ : Fin 1 ↦ p.2)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_snd
  have h := (measurable_schurFlagHaarDividedWeight S q σ).comp
    ((measurable_fst.prodMk hz).prodMk (measurable_const (a:=(0:P))))
  exact h

set_option maxHeartbeats 500000 in
theorem measurable_crossoverRankOneHaarProfileWeight (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    Measurable (crossoverRankOneHaarProfileWeight d q a) := by
  let E (u : ComplexUnitary R) := (u,a)
  have hE : Measurable E := measurable_prodMk_right (y:=a)
  let F (p : ComplexUnitary R × ℂ) := crossoverRankOneHaarProfileWeight d q p.2 p.1
  have hF : Measurable F := measurable_crossoverRankOneHaarWeight_source d q
  change Measurable (F ∘ E)
  exact hF.comp hE

end NHBandPoisson
