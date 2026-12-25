module

public import NHBandPoisson.PoissonRatioBranchIntegral

/-! Conditional and reweighted forms of (4.4), as stated at the end
of §4.1, Step 1. Each law is normalized separately. The proof uses
the unscaled fixed-branch drift (B.7). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- The same constants for every admissible share and branch. -/
def BranchRatioBounds (W : ℕ) (r j : Fin (n+1)) (C : ℝ) (μ : Measure (Fin n → ℝ)) : Prop :=
  let ν := (μ univ)⁻¹ • μ
  let S := probeLogRatio r j
  let d : ℝ := openBlockDistance r j
  IsProbabilityMeasure ν ∧
    (∀ p ∈ Icc (1/4:ℝ) (3/4), Integrable (fun y ↦ Real.exp (-p*S y)) ν ∧
      (∫ y, Real.exp (-p*S y) ∂ν) ≤ C * Real.exp (-d/(32*W))) ∧
    Integrable (fun y ↦ Real.exp (S y/2)) ν ∧
      (∫ y, Real.exp (S y/2) ∂ν) ≤ C * Real.exp (C*d/W)

theorem poisson_branch_ratios {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0<n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1), ∀ u ∈ Icc (0:ℝ) 1, ∀ b : Bool,
      BranchRatioBounds W r j C (growingDensityPinnedBranchTiltedMeasure W r b q u) := by
  obtain ⟨D,hD,h⟩ := probe_branch_gain hδ hδ'
  let C := max (2*Real.exp (2*D)) (1+1/δ)
  have hC : 2*Real.exp (2*D) ≤ C := le_max_left _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) hC,?_⟩
  filter_upwards [h,eventually_probeRatioRemainder D,eventually_ge_atTop 1]
    with W hW hε hw n hn hn' q hq r j u hu b
  unfold BranchRatioBounds
  intro ν S d
  have hw' : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hm := hW n hn hn' q hq r j u hu b
  refine ⟨(hm 0 (by norm_num)).1,?_,?_⟩
  · intro p hp
    obtain ⟨_,hI,hB⟩ := hm p (abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩)
    refine ⟨hI,hB.trans ((probeRatioGain_interval hw' hδ hq hd hp hε).trans ?_)⟩
    rw [show -((1/32)/W)*d = -d/(32*W) by ring]
    exact mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
  · have he (s : ℝ) : -(-1/2)*s = s/2 := by ring
    have hh := (hm (-1/2) (by norm_num)).2
    simp_rw [he] at hh
    refine ⟨hh.1,hh.2.trans ((probeRatioGain_inverse_all hw' hδ hq hd hε).trans ?_)⟩
    rw [mul_div_assoc]
    exact mul_le_mul hC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (div_nonneg hd hw'.le))) (Real.exp_nonneg _) (by unfold C; positivity)

/-- Every fixed conditional density, and also its reweighting by
exp(−Wtu), satisfy (4.4) with one common constant. -/
theorem poisson_equation_4_4_reweighted {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0<n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1), ∀ u ∈ Icc (0:ℝ) 1, ∀ b : Bool,
      let μ := growingDensityPinnedBranchTiltedMeasure W r b q u
      BranchRatioBounds W r j C μ ∧
      BranchRatioBounds W r j C (μ.withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (-(W:ℝ)*growingDensityIncrementTilt r q y*u)))) := by
  obtain ⟨C,hC,h⟩ := poisson_branch_ratios hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W hW n hn hn' q hq r j u hu b
  dsimp only
  rw [probe_branch_reweight]
  exact ⟨hW n hn hn' q hq r j u hu b,hW n hn hn' q hq r j 0 ⟨le_rfl,zero_le_one⟩ b⟩


end NHBandPoisson

