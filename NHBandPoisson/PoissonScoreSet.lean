module

public import NHBandPoisson.PoissonTiltBranch

/-! Eliminate the omitted share by projection along a compact interval.
This gives one closed set of profiles for both branches and all shares. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeScoreSet (W : ℕ) (r : Fin (n+1)) (q : ℝ) :=
  {y : Fin n → ℝ | ∃ u ∈ Icc (0:ℝ) 1,ProbeScoreSmall W r q u y}

private theorem probeScore_continuous (r : Fin (n+1)) (q : ℝ) (i : Fin n) :
    Continuous (fun x : (Fin n → ℝ) × Icc (0:ℝ) 1 ↦
      openPathEdgeScore (growingDensityPinEnergyCoefficient r q x.2.val) x.1 i) := by
  have hc (j : Fin (n+1)) : Continuous (fun x : (Fin n → ℝ) × Icc (0:ℝ) 1 ↦ growingDensityPinEnergyCoefficient r q x.2.val j) := by
    unfold growingDensityPinEnergyCoefficient
    split <;> fun_prop
  have hr (j : Fin (n+1)) : Continuous (fun x : (Fin n → ℝ) × Icc (0:ℝ) 1 ↦ openPathVertexRatio x.1 j) := by
    unfold openPathVertexRatio openPathVertexLeft openPathVertexRight
    refine (continuous_const.add (continuous_finsetSum _ fun i _ ↦ ?_)).add
      (continuous_finsetSum _ fun i _ ↦ ?_) <;> split <;> fun_prop
  have hs (j : Fin (n+1)) : Continuous (fun x : (Fin n → ℝ) × Icc (0:ℝ) 1 ↦
      ratioEnergySlope (growingDensityPinEnergyCoefficient r q x.2.val j)
        (openPathVertexRatio x.1 j)) :=
    (continuous_const.div (hr j) (fun x ↦ (openPathVertexRatio_pos _ _).ne')).sub
      ((continuous_const.mul (hc j)).div ((hr j).pow 2)
        (fun x ↦ pow_ne_zero _ (openPathVertexRatio_pos _ _).ne'))
  simp only [openPathEdgeScore_eq_slope]
  exact (((continuous_apply i).comp continuous_fst).rexp.mul (hs i.castSucc)).sub
    (((continuous_apply i).comp continuous_fst).neg.rexp.mul (hs i.succ))

theorem isClosed_probeScoreSet (W : ℕ) (r : Fin (n+1)) (q : ℝ) :
    IsClosed (probeScoreSet W r q) := by
  let S := {x : (Fin n → ℝ) × Icc (0:ℝ) 1 | ProbeScoreSmall W r q x.2.val x.1}
  have hs : IsClosed S := by
    unfold S ProbeScoreSmall
    rw [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (probeScore_continuous r q i).abs continuous_const
  have he : probeScoreSet W r q = Prod.fst '' S := by
    ext y
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨(y,⟨u,hu⟩),h,rfl⟩
    · rintro ⟨⟨x,u⟩,h,rfl⟩
      exact ⟨u.val,u.property,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

end NHBandPoisson

