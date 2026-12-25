module

public import NHBandPoisson.PoissonSwitchBridgeEnergyScaledSmallTailTermSlope
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Summable derivative bounds on compact positive intervals allow
the scaled small-energy series to be differentiated term by term. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem exp_poissonSwitchBridgeEnergySeriesParameter_sq_gap_le_geometric
    {x R : ℝ} (hx : 0 < x) (hR : x ≤ R) (n : ℕ) :
    let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
    let β := (b 0)^2
    Real.exp (-((b n)^2-β)/(2*x)) ≤ Real.exp (-4*β/R)^n := by
  intro b β
  have hβ : 0 < β := sq_pos_of_pos (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0)
  have hGap := poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge n
  have hB : 4*β*(n:ℝ)/R ≤ ((b n)^2-β)/(2*x) := by
    calc
      _ ≤ 4*β*(n:ℝ)/x := div_le_div_of_nonneg_left (by positivity) hx hR
      _ = (8*β*(n:ℝ))/(2*x) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hGap (by positivity)
  rw [← Real.exp_nat_mul,show (n:ℝ)*(-4*β/R) = -(4*β*(n:ℝ)/R) by ring]
  exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hB)

theorem summable_poissonSwitchBridgeEnergyScaledSmallTailTerm {x : ℝ} (hx : 0 < x) :
    Summable (poissonSwitchBridgeEnergyScaledSmallTailTerm x) := by
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let β := (b 0)^2
  let Z := 1/(Real.sqrt Real.pi*Real.sqrt (b 0))
  let r := Real.exp (-4*β/x)
  let c := reciprocalSqrtSeriesCoefficient
  have hβ : 0 < β := sq_pos_of_pos (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hx)
  have hS : Summable (fun n ↦ c n*r^n*Z) :=
    (hasSum_reciprocalSqrtSeries (Real.exp_pos _).le hr).summable.mul_right _
  refine hS.of_nonneg_of_le (poissonSwitchBridgeEnergyScaledSmallTailTerm_nonneg hx.le) fun n ↦ ?_
  have hd : 0 ≤ (b n)^2-β := (by positivity : 0 ≤ 8*β*(n:ℝ)).trans
    (poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge n)
  have hE : Real.exp ((β-(b n)^2)/x) ≤ r^n := by
    refine le_trans ?_ (exp_poissonSwitchBridgeEnergySeriesParameter_sq_gap_le_geometric hx le_rfl n)
    have h := div_le_div_of_nonneg_left hd hx (show x ≤ 2*x by linarith)
    exact Real.exp_le_exp.mpr (by
      rw [show β-(b n)^2 = -((b n)^2-β) by ring]
      simpa only [neg_div] using neg_le_neg h)
  have hB := reciprocalGaussianGammaFactor_bounds
    (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos n) hx.le
  have hZ : 1/(Real.sqrt Real.pi*Real.sqrt (b n)) ≤ Z :=
    div_le_div_of_nonneg_left zero_le_one
      (by positivity [poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0])
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_le n))
        (Real.sqrt_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hE (reciprocalSqrtSeriesCoefficient_pos n).le)
    (hB.2.trans hZ) hB.1
    (mul_nonneg (reciprocalSqrtSeriesCoefficient_pos n).le (pow_nonneg (Real.exp_pos _).le _))

def poissonSwitchBridgeEnergyScaledSmallTailRealSeries (x : ℝ) : ℝ :=
  ∑' n, poissonSwitchBridgeEnergyScaledSmallTailTerm x n

def poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope (x : ℝ) : ℝ :=
  ∑' n, poissonSwitchBridgeEnergyScaledSmallTailTermSlope x n

set_option maxHeartbeats 4350000 in
theorem summable_and_hasDerivAt_poissonSwitchBridgeEnergyScaledSmallTailRealSeries {x : ℝ}
    (hx : 0 < x) :
    Summable (poissonSwitchBridgeEnergyScaledSmallTailTermSlope x) ∧
    HasDerivAt poissonSwitchBridgeEnergyScaledSmallTailRealSeries
      (poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x) x := by
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let β := (b 0)^2
  let Z := 1/(Real.sqrt Real.pi*Real.sqrt (b 0))
  let l := x/2
  let R := 2*x
  let r := Real.exp (-4*β/R)
  let A (n : ℕ) := ((2/l+3/(16*β))*Z)*(reciprocalSqrtSeriesCoefficient n*r^n)
  have hβ : 0 < β := sq_pos_of_pos (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0)
  have hl : 0 < l := half_pos hx
  have hR : 0 < R := by unfold R; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity [poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0]
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hR)
  have hA : Summable A := (hasSum_reciprocalSqrtSeries (Real.exp_pos _).le hr).summable.mul_left _
  have hx' : x ∈ Ioo l R := ⟨half_lt_self hx,by unfold R; linarith⟩
  have hB (n : ℕ) (y : ℝ) (hy : y ∈ Ioo l R) :
      ‖poissonSwitchBridgeEnergyScaledSmallTailTermSlope y n‖ ≤ A n := by
    have hy' : 0 < y := hl.trans hy.1
    have hDiv : 2/y ≤ 2/l := div_le_div_of_nonneg_left (by norm_num) hl hy.1.le
    have hExp := exp_poissonSwitchBridgeEnergySeriesParameter_sq_gap_le_geometric hy' hy.2.le n
    refine (norm_poissonSwitchBridgeEnergyScaledSmallTailTermSlope_le hy' n).trans ?_
    change (2/y+3/(16*β))*Z*reciprocalSqrtSeriesCoefficient n*
      Real.exp (-((b n)^2-β)/(2*y)) ≤ _
    calc
      _ = ((2/y+3/(16*β))*Z)*(reciprocalSqrtSeriesCoefficient n*
          Real.exp (-((b n)^2-β)/(2*y))) := by ring
      _ ≤ A n := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add hDiv le_rfl) hZ)
        (mul_le_mul_of_nonneg_left hExp (reciprocalSqrtSeriesCoefficient_pos n).le)
        (mul_nonneg (reciprocalSqrtSeriesCoefficient_pos n).le (Real.exp_pos _).le) (by positivity)
  refine ⟨hA.of_norm_bounded (fun n ↦ hB n x hx'),?_⟩
  exact hasDerivAt_tsum_of_isPreconnected hA isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y hy ↦ hasDerivAt_poissonSwitchBridgeEnergyScaledSmallTailTerm (hl.trans hy.1) n) hB hx'
    (summable_poissonSwitchBridgeEnergyScaledSmallTailTerm hx) hx'

end NHBandPoisson.PlanarPoissonSample
