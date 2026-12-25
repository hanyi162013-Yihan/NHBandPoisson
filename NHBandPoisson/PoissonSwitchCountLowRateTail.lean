module

public import NHBandPoisson.PoissonCountNormalizedSwitchBridge
public import NHBandPoisson.PoissonSwitchFourthMoment

/-! The fourth centered count moment gives a quantitative bound on
the event that the observed switch rate falls well below its limit. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_measureReal_poissonSwitchCountRealRate_lt_half_le :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ, 0 < n →
      law.real {p | poissonSwitchCountRealRate n p < (4/Real.pi)/2} ≤ C/(n:ℝ)^2 := by
  obtain ⟨B,hB,hMom⟩ := exists_integrable_centeredPoissonLineSwitchCountReal_four_and_le_nat
  let L := 4/Real.pi
  have hL : 0 < L := by unfold L; positivity
  refine ⟨B/(L/2)^4,by positivity,fun n hn ↦ ?_⟩
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := ((n:ℝ)*(L/2))^4
  have hd : 0 < d := by unfold d; positivity
  let F (p : State) := (poissonLineSwitchCountReal (n:ℝ) p-(n:ℝ)*L)^4
  have hF : 0 ≤ᵐ[law] F := ae_of_all _ fun p ↦ by unfold F; positivity
  have hSub : {p | poissonSwitchCountRealRate n p < L/2} ⊆ {p | d ≤ F p} := by
    intro p hp
    change poissonLineSwitchCountReal (n:ℝ) p/(n:ℝ) < L/2 at hp
    have h := (div_lt_iff₀ hn₀).mp hp
    have hNeg : (n:ℝ)*(L/2) ≤ -(poissonLineSwitchCountReal (n:ℝ) p-(n:ℝ)*L) := by linarith
    calc
      _ ≤ (-(poissonLineSwitchCountReal (n:ℝ) p-(n:ℝ)*L))^4 :=
        pow_le_pow_left₀ (by positivity) hNeg 4
      _ = F p := by unfold F; ring
  have hM := mul_meas_ge_le_integral_of_nonneg hF (hMom n).1 d
  have hBound : law.real {p | poissonSwitchCountRealRate n p < L/2} ≤ B*(n:ℝ)^2/d := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub) hd.le).trans (hM.trans (hMom n).2)
  refine hBound.trans_eq ?_
  unfold d
  field_simp [hn₀.ne',hL.ne']

end NHBandPoisson.PlanarPoissonSample
