module

public import NHBandPoisson.RealDensityDerivativeChain

/-! A continuous density and its derivatives are uniquely determined
by the upper-tail probabilities of their law. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson.RealDensityDerivativeChain

def restrictOrder {P : Measure ℝ} {m n : ℕ} (D : RealDensityDerivativeChain P m)
    (h : n ≤ m) : RealDensityDerivativeChain P n where
  value := D.value
  bound := D.bound
  bounds j hj := D.bounds j (hj.trans h)
  nonneg := D.nonneg
  hasDeriv j hj := D.hasDeriv j (hj.trans_le h)
  tailIntegral := D.tailIntegral

theorem value_eq_of_same_law {P : Measure ℝ} {m n : ℕ}
    (D : RealDensityDerivativeChain P m) (E : RealDensityDerivativeChain P n)
    {j : ℕ} (hj : j ≤ m) (hj' : j ≤ n) : D.value j = E.value j := by
  induction j with
  | zero =>
    funext x
    exact (hasDerivAt_cdf_of_tail_integral (D.bounds 0 hj).continuous D.tailIntegral x).unique
      (hasDerivAt_cdf_of_tail_integral (E.bounds 0 hj').continuous E.tailIntegral x)
  | succ k hk =>
    have h := hk (by omega) (by omega)
    funext x
    have hD := D.hasDeriv k (by omega) x
    rw [h] at hD
    exact hD.unique (E.hasDeriv k (by omega) x)

end NHBandPoisson.RealDensityDerivativeChain

namespace NHBandPoisson

def realDensityDerivativeValue (P : Measure ℝ) (j : ℕ) : ℝ → ℝ := by
  classical
  exact if h : Nonempty (RealDensityDerivativeChain P j) then (Classical.choice h).value j else 0

theorem realDensityDerivativeValue_eq_of_chain {P : Measure ℝ} {m j : ℕ}
    (D : RealDensityDerivativeChain P m) (hj : j ≤ m) :
    realDensityDerivativeValue P j = D.value j := by
  classical
  have h : Nonempty (RealDensityDerivativeChain P j) := ⟨D.restrictOrder hj⟩
  unfold realDensityDerivativeValue
  rw [dif_pos h]
  exact (Classical.choice h).value_eq_of_same_law D le_rfl hj

end NHBandPoisson
