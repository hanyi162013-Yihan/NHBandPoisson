module

public import NHBandPoisson.PoissonUnitSwitchCovariance
public import NHBandPoisson.NonnegativeMixingAverages
public import NHBandPoisson.PoissonLineSwitchCountAdditivity

/-! The actual geometric switch count has variance bounded linearly
in the length of an integer observation window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def poissonLineSwitchCountReal (r : ℝ) (p : State) : ℝ :=
  (poissonLineSwitchCount (Ioo 0 r) p).toReal

def poissonUnitSwitchSum (n : ℕ) (p : State) : ℝ :=
  ∑ j ∈ Finset.range n, (poissonUnitSwitchCount (j:ℝ) p:ℝ)

theorem ae_poissonLineSwitchCountReal_eq_unitSum (n : ℕ) :
    poissonLineSwitchCountReal (n:ℝ) =ᵐ[law] poissonUnitSwitchSum n := by
  filter_upwards [ae_poissonLineSwitchCount_Ioo_nat_eq_sum_unit] with p hp
  rw [poissonLineSwitchCountReal,poissonUnitSwitchSum,hp n,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast]

theorem memLp_poissonUnitSwitchSum (n : ℕ) : MemLp (poissonUnitSwitchSum n) 2 law :=
  memLp_partialObservationSum (fun j ↦ memLp_real_poissonUnitSwitchCount (j:ℝ)) n

theorem memLp_poissonLineSwitchCountReal_nat (n : ℕ) : MemLp (poissonLineSwitchCountReal (n:ℝ)) 2 law :=
  (memLp_poissonUnitSwitchSum n).ae_eq (ae_poissonLineSwitchCountReal_eq_unitSum n).symm

theorem integral_poissonUnitSwitchSum (n : ℕ) :
    (∫ p,poissonUnitSwitchSum n p ∂law) = (n:ℝ)*(4/Real.pi) := by
  unfold poissonUnitSwitchSum
  rw [integral_finsetSum (Finset.range n) (fun (j : ℕ) _ ↦ (memLp_real_poissonUnitSwitchCount (j:ℝ)).integrable (by norm_num))]
  simp only [integral_poissonUnitSwitchCount,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem summable_switchCovarianceEnvelope (C : ℝ) :
    Summable (fun k : ℤ ↦ C*Real.exp (-(Real.pi*|(k:ℝ)|/32))) := by
  apply Summable.mul_left
  have h : Summable (fun k : ℕ ↦ Real.exp (-(Real.pi*(k:ℝ)/32))) := by
    convert Real.summable_exp_nat_mul_iff.mpr (show -(Real.pi/32) < 0 by linarith [Real.pi_pos]) using 1
    funext k
    congr 1
    ring
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hAbs (k : ℕ) : |(k:ℝ)| = (k:ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,hAbs] using h

theorem exists_poissonUnitSwitchFinsetVariance_le :
    ∃ D > (0:ℝ), ∀ s : Finset ℕ,
      Var[fun p ↦ ∑ j ∈ s, (poissonUnitSwitchCount (j:ℝ) p:ℝ);law] ≤ (s.card:ℝ)*D := by
  obtain ⟨C,hC,hCov⟩ := exists_abs_covariance_poissonUnitSwitchCount_le_exp
  let g (k : ℤ) := C*Real.exp (-(Real.pi*|(k:ℝ)|/32))
  let D := (∑' k, g k)+1
  have hG (k : ℤ) : 0 ≤ g k := mul_nonneg hC.le (Real.exp_nonneg _)
  have hD : 0 < D := add_pos_of_nonneg_of_pos (tsum_nonneg hG) zero_lt_one
  refine ⟨D,hD,?_⟩
  intro s
  have h := variance_finsetObservationSum_le law (X := fun j p ↦ (poissonUnitSwitchCount (j:ℝ) p:ℝ))
    (fun j ↦ memLp_real_poissonUnitSwitchCount (j:ℝ)) (summable_switchCovarianceEnvelope C) hG
    (fun i j ↦ by
      have hd : dist (i:ℝ) (j:ℝ) = |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| := by
        rw [Real.dist_eq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      simpa only [g,hd] using hCov (i:ℝ) (j:ℝ)) s
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))

theorem exists_poissonLineSwitchCountReal_variance_le_nat :
    ∃ D > (0:ℝ), ∀ n : ℕ, Var[poissonLineSwitchCountReal (n:ℝ);law] ≤ (n:ℝ)*D := by
  obtain ⟨D,hD,hVar⟩ := exists_poissonUnitSwitchFinsetVariance_le
  refine ⟨D,hD,fun n ↦ ?_⟩
  rw [variance_congr (ae_poissonLineSwitchCountReal_eq_unitSum n)]
  change Var[fun p ↦ ∑ j ∈ Finset.range n, (poissonUnitSwitchCount (j:ℝ) p:ℝ);law] ≤ _
  simpa only [Finset.card_range] using hVar (Finset.range n)

theorem exists_real_poissonLineSwitchCountRate_deviation_le_nat :
    ∃ D > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      law.real {p | ε ≤ |poissonLineSwitchCountReal (n:ℝ) p/(n:ℝ)-4/Real.pi|} ≤
        D/((n:ℝ)*ε^2) := by
  obtain ⟨D,hD,hVar⟩ := exists_poissonLineSwitchCountReal_variance_le_nat
  refine ⟨D,hD,?_⟩
  intro n hn ε hε
  have hMean : (∫ p,poissonLineSwitchCountReal (n:ℝ) p ∂law) = (n:ℝ)*(4/Real.pi) :=
    (integral_congr_ae (ae_poissonLineSwitchCountReal_eq_unitSum n)).trans (integral_poissonUnitSwitchSum n)
  exact real_average_deviation_le law (memLp_poissonLineSwitchCountReal_nat n) hn hMean (hVar n) hε

end PlanarPoissonSample

end NHBandPoisson
