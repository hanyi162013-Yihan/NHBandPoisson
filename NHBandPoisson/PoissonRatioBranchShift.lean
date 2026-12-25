module

public import NHBandPoisson.PoissonRatioBranchSlope
public import NHBandPoisson.PoissonRatioBranchEnergy

/-! Section 4.1, Step 4 before averaging in the omitted share.
The translated log density gains the same bracket even with the
coefficient (1−u)q at the pin. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def branchLogDensity (W : ℕ) (r : Fin (n+1)) (b : Bool) (q u : ℝ) (y : Fin n → ℝ) :=
  -(W:ℝ) * openPathPotential (growingDensityPinEnergyCoefficient r q u) y +
    Real.log (growingDensityPinnedBranchPrefactor W r b q y)

set_option maxHeartbeats 1100000 in
theorem probe_branch_shift_lower {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0<n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p|≤1 → ∀ b : Bool,
      -p*probeLogRatio r j y + probeRatioGain W q p D (openBlockDistance r j) ≤
        branchLogDensity W r b q u (y+probeRatioShift r j W q p) -
          branchLogDensity W r b q u y := by
  obtain ⟨C,hC,hV⟩ := probe_branch_potential_slope hδ hδ'
  obtain ⟨B,hB,hP⟩ := probe_branch_slope hδ hδ'
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hV,hP] with W he hg n hn hn' q hq r j u hu y hy p hp b
  let d := (openBlockDistance r j:ℝ)
  let τ := d / probeRatioScale W q
  let x := probeRatioShift r j W q p
  let Y (t : ℝ) := y + t • x
  let F (t : ℝ) := branchLogDensity W r b q u (Y t)
  let Q := growingDensityPinEnergyCoefficient r q u
  let V (t : ℝ) := openPathPotential Q (Y t)
  let v (t : ℝ) := ∑ i,x i * openPathEdgeScore Q (Y t) i
  let H (t : ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r b q (Y t))
  have hE := he n hn hn' q hq r j u hu y hy p hp
  have hG := hg n hn hn' q hq r j u hu y hy p hp b
  have hF (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (-(W:ℝ)*v t + deriv H t) t := by
    have hv : HasDerivAt V (v t) t := hasDerivAt_openPathPotential Q y x t
    exact (hv.const_mul (-(W:ℝ))).add (hG t ht).1
  have hR : 0 ≤ B*probeRatioRemainder W*(d/W) := by
    unfold probeRatioRemainder openPathLogCubeCutoff d
    positivity
  have hh (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      -p * probeLogRatio r j y + τ*((p/2 - |p|/32) - p^2*t) -
        (2*(C+B) + (C+B)*probeRatioRemainder W*(d/W)) ≤ -(W:ℝ)*v t + deriv H t := by
    have hv : (W:ℝ)*v t - p*(probeLogRatio r j y + p*τ*t) ≤
        C+C*probeRatioRemainder W*(d/W) := (abs_le.mp (hE t (Ioo_subset_Icc_self ht))).2
    have hh' : -(|p| * τ/32+B) ≤ deriv H t - p*τ/2 :=
      (abs_le.mp (hG t (Ioo_subset_Icc_self ht)).2).1
    linarith only [hv,hh',hR,hC,hB]
  have h := probeLogShift_le hF hh
  simp only [F,Y,one_smul,zero_smul,add_zero] at h
  exact h


end NHBandPoisson

