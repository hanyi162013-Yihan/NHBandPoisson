module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailScaledSeries
public import NHBandPoisson.ReciprocalGaussianGammaFactorDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Every term after the first is exponentially small relative to
the leading small-energy probability. -/

@[expose] public noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 6400000 in
theorem exists_smallTailSeries_remainder_exponential_bound :
    let b := poissonSwitchBridgeEnergySmallTailSeriesParameter 0
    let β := b^2
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioc (0:ℝ) 1,
      let R := Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal-
        K*reciprocalGaussianGammaFactor b x
      0 ≤ R ∧ R ≤ M*Real.exp (-4*β/x) := by
  intro b₀ β K
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let c := reciprocalSqrtSeriesCoefficient
  let Z := 1/(Real.sqrt Real.pi*Real.sqrt b₀)
  let q := Real.exp (-4*β)
  let A (n : ℕ) := c n*q^n*Z
  let F := poissonSwitchBridgeEnergyScaledSmallTailTerm
  have hb (n : ℕ) : 0 < b n := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos n
  have hβ : 0 < β := sq_pos_of_pos (hb 0)
  have hZ : 0 ≤ Z := by unfold Z; positivity [hb 0]
  have hQ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hA (n : ℕ) : 0 ≤ A n := mul_nonneg
    (mul_nonneg (reciprocalSqrtSeriesCoefficient_pos n).le (pow_nonneg hq _)) hZ
  have hS : Summable A := (hasSum_reciprocalSqrtSeries hq hQ).summable.mul_right _
  have hS' : Summable (fun n ↦ A (n+1)) :=
    hS.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨K*(∑' n, A (n+1)),mul_nonneg hK (tsum_nonneg (fun n ↦ hA (n+1))),?_⟩
  intro x hx
  let E := Real.exp (-4*β/x)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE' : E ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.1.le)
  have hBound (n : ℕ) (hn : 0 < n) : F x n ≤ A n*E := by
    have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hd : 8*β*(n:ℝ) ≤ (b n)^2-β := poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge n
    have hN := mul_le_mul_of_nonneg_left hnR (show 0 ≤ 4*β by positivity)
    have hdn : 4*β+4*β*(n:ℝ) ≤ (b n)^2-β := (by nlinarith only [hN] :
      4*β+4*β*(n:ℝ) ≤ 8*β*(n:ℝ)).trans hd
    have hnum : 0 ≤ 4*β*(n:ℝ) := by positivity
    have he₀ : 4*β*(n:ℝ) ≤ (4*β*(n:ℝ))/x := (le_div_iff₀ hx.1).mpr
      ((mul_le_mul_of_nonneg_left hx.2 hnum).trans_eq (mul_one _))
    have he₁ : 4*β/x+4*β*(n:ℝ) ≤ ((b n)^2-β)/x := by
      calc
        _ ≤ 4*β/x+(4*β*(n:ℝ))/x := by linarith only [he₀]
        _ ≤ _ := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hdn hx.1.le
    have hExp : Real.exp ((β-(b n)^2)/x) ≤ E*q^n := by
      unfold E q
      rw [← Real.exp_nat_mul,← Real.exp_add,show (β-(b n)^2)/x = -(((b n)^2-β)/x) by ring]
      apply Real.exp_le_exp.mpr
      have he₂ : -4*β/x+(n:ℝ)*(-4*β) = -(4*β/x+4*β*(n:ℝ)) := by ring
      rw [he₂]
      exact neg_le_neg he₁
    have hBN : b₀ ≤ b n := by
      change b 0 ≤ b n
      unfold b poissonSwitchBridgeEnergySmallTailSeriesParameter
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) n])
        poissonSwitchBridgeEnergyLaplaceRootScale_pos.le
    have hB := reciprocalGaussianGammaFactor_bounds (hb n) hx.1.le
    have hh : 1/(Real.sqrt Real.pi*Real.sqrt (b n)) ≤ Z :=
      div_le_div_of_nonneg_left zero_le_one (by positivity [hb 0])
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBN) (Real.sqrt_nonneg _))
    have hc := (reciprocalSqrtSeriesCoefficient_pos n).le
    calc
      F x n ≤ c n*(E*q^n)*Z := mul_le_mul (mul_le_mul_of_nonneg_left hExp hc) (hB.2.trans hh)
        hB.1 (mul_nonneg hc (mul_nonneg hE (pow_nonneg hq _)))
      _ = A n*E := by unfold A; ring
  have hF₀ (n : ℕ) : 0 ≤ F x n := poissonSwitchBridgeEnergyScaledSmallTailTerm_nonneg hx.1.le n
  have hFS : Summable (F x) := hS.of_nonneg_of_le hF₀ fun n ↦ by
    by_cases hn : n = 0
    · subst n
      unfold F A c
      simp only [poissonSwitchBridgeEnergyScaledSmallTailTerm_zero,reciprocalSqrtSeriesCoefficient_zero,pow_zero,one_mul]
      exact (reciprocalGaussianGammaFactor_bounds (hb 0) hx.1.le).2
    · exact (hBound n (Nat.pos_of_ne_zero hn)).trans (mul_le_of_le_one_right (hA n) hE')
  have hTailS : Summable (fun n ↦ F x (n+1)) :=
    hFS.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
  have hWhole : (∑' n, F x n) = F x 0+∑' n, F x (n+1) := by
    simpa only [Finset.sum_range_one] using (hFS.sum_add_tsum_nat_add 1).symm
  have hTail : (∑' n, F x (n+1)) ≤ (∑' n, A (n+1))*E := by
    rw [← tsum_mul_right]
    exact hTailS.tsum_le_tsum (fun n ↦ hBound (n+1) (Nat.succ_pos n)) (hS'.mul_right E)
  have hEq : Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal-
      K*reciprocalGaussianGammaFactor b₀ x = K*(∑' n, F x (n+1)) := by
    rw [exp_mul_poissonSwitchBridgeEnergySmallTailSeries_eq_tsum hx.1 hFS,hWhole]
    unfold F
    rw [poissonSwitchBridgeEnergyScaledSmallTailTerm_zero]
    ring
  rw [hEq]
  exact ⟨mul_nonneg hK (tsum_nonneg fun n ↦ hF₀ (n+1)),
    (mul_le_mul_of_nonneg_left hTail hK).trans_eq (by ring)⟩

end NHBandPoisson.PlanarPoissonSample
