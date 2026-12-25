module

public import NHBandPoisson.CrossoverPositiveCubicRawReadout
public import NHBandPoisson.CrossoverPositiveFrameWickVariance

/-! The Wick variance of the original positive score equals the
crossing contraction of the closed cubic trace walks. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverPositiveCubicWordLag {k : ℕ} (t : CrossoverPositiveCubicWordTerm k) (i : Fin 3) : Fin 2 :=
  (crossoverPositiveCubicWordIndex t i).1

def crossoverPositiveCubicWordLabel {k : ℕ} (t : CrossoverPositiveCubicWordTerm k) (i : Fin 3) : K[k] :=
  (crossoverPositiveCubicWordIndex t i).2

theorem crossoverNormalizedFrameWickSum_eq_wordWickScore {k L : ℕ} (w : ℕ→ℝ) (m : ℕ) :
    (crossoverNormalizedFrameWickSum (k:=k) 0 w m : (Fin L×K[k+1]→ℝ)→ℝ)=
      crossoverAdjacentWickScore (crossoverPositiveCubicWordCoefficient (k:=k+1))
        crossoverPositiveCubicWordLag crossoverPositiveCubicWordLabel w m := by
  calc
    _ = crossoverAdjacentWickScore (crossoverCubicWickComponentCoefficient (k:=k) 0)
        crossoverFrameWickComponentLag crossoverFrameWickComponentLabel w m :=
      funext (crossoverNormalizedFrameWickSum_eq_adjacentWickScore 0 w m)
    _ = _ := crossoverAdjacentWickScore_congr_raw _ _ _ _ _ _
      (fun z ↦ (crossoverAdjacentRawCubic_frame_eq_coefficient 0 z).trans
        (crossoverAdjacentRawCubic_word_eq_coefficient z).symm) w m

def crossoverPositiveWordWickVariance (k : ℕ) (v r : ℝ) : ℝ :=
  v^3*crossoverAdjacentWickARContraction crossoverPositiveCubicWordLag crossoverPositiveCubicWordLabel
    (crossoverPositiveCubicWordCoefficient (k:=k)) (crossoverAdjacentCubicLagFactors r)

theorem crossoverPositiveWickVariance_critical_eq_wordVariance (k : ℕ) :
    crossoverPositiveWickVariance k 0=
      crossoverPositiveWordWickVariance (k+1) (3*Real.sqrt 3/2) (Real.sqrt 3-2) := by
  let q : ℕ→ℝ := fun _ ↦ 0
  have hq : Tendsto q atTop (𝓝 0) := tendsto_const_nhds
  have hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-(1:ℝ) := Eventually.of_forall fun _ ↦ by norm_num [q]
  have h := tendsto_integral_sq_crossoverNormalizedFrameWickSum k (δ:=1)
    (by norm_num) le_rfl le_rfl (by norm_num) q hq hBulk id tendsto_id
  have hE (n : ℕ) :
      (crossoverNormalizedFrameWickSum (k:=k) 0 (crossoverScalarARWeight 0 n) n :
        (Fin n×K[k+1]→ℝ)→ℝ)=
      crossoverAdjacentWickScore (crossoverPositiveCubicWordCoefficient (k:=k+1))
        crossoverPositiveCubicWordLag crossoverPositiveCubicWordLabel (crossoverScalarARWeight 0 n) n :=
    crossoverNormalizedFrameWickSum_eq_wordWickScore _ _
  simp only [q,id_eq,hE] at h
  have h' := tendsto_integral_sq_crossoverAdjacentWickScore_AR
    crossoverPositiveCubicWordLag crossoverPositiveCubicWordLabel (δ:=1) (by norm_num) le_rfl
    le_rfl (by norm_num) q hq hBulk id tendsto_id
    (fun _ ↦ crossoverPositiveCubicWordCoefficient (k:=k+1))
    (crossoverPositiveCubicWordCoefficient (k:=k+1)) (fun _ ↦ tendsto_const_nhds)
  simp only [q,id_eq,crossoverScalarInfiniteVariance_critical,crossoverScalarARParameter_critical] at h'
  exact tendsto_nhds_unique h h'

end NHBandPoisson
