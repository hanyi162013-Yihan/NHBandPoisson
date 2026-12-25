module

public import NHBandPoisson.GinibreCausalFilterWindow
public import NHBandPoisson.GinibreAngularLinearFilter

/-! Finite cyclic filter tails have geometric moment bounds from the
marginal moments alone. The increment law need not be a product law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ginibreCyclicGeometricWindow (prev : J → J) (a : ℝ) (K N : ℕ) (z : J → E) (i : J) : E :=
  ∑ d ∈ Finset.Ico K N, a^d • z (prev^[d] i)

theorem ginibreCyclicGeometricWindow_zero (prev : J → J) (a : ℝ) (N : ℕ) (z : J → E) (i : J) :
    ginibreCyclicGeometricWindow prev a 0 N z i = ginibreCyclicGeometricSum prev a N z i := by
  simp only [ginibreCyclicGeometricWindow,ginibreCyclicGeometricSum,Nat.Ico_zero_eq_range]

theorem ginibreCyclicGeometricSum_sub_eq_window (prev : J → J) (a : ℝ) {K N : ℕ} (hKN : K ≤ N)
    (z : J → E) (i : J) :
    ginibreCyclicGeometricSum prev a N z i - ginibreCyclicGeometricSum prev a K z i =
      ginibreCyclicGeometricWindow prev a K N z i := by
  rw [← ginibreCyclicGeometricWindow_zero,← ginibreCyclicGeometricWindow_zero]
  unfold ginibreCyclicGeometricWindow
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le K) hKN,add_sub_cancel_left]

theorem memLp_ginibreCyclicGeometricWindow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (z : J → Ω → E) (hz : ∀ j, MemLp (z j) p μ)
    (prev : J → J) (a : ℝ) (K N : ℕ) (i : J) :
    MemLp (fun x ↦ ginibreCyclicGeometricWindow prev a K N (fun j ↦ z j x) i) p μ := by
  unfold ginibreCyclicGeometricWindow
  exact memLp_finsetSum _ fun d _ ↦ (hz (prev^[d] i)).const_smul (a^d)

theorem eLpNorm_ginibreCyclicGeometricWindow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p B : ℝ≥0∞} (hp : 1 ≤ p) (z : J → Ω → E) (hz : ∀ j, eLpNorm (z j) p μ ≤ B)
    (prev : J → J) {a r : ℝ} (ha : |a| ≤ r) (hr : r < 1) (K N : ℕ) (i : J) :
    eLpNorm (fun x ↦ ginibreCyclicGeometricWindow prev a K N (fun j ↦ z j x) i) p μ ≤
      ENNReal.ofReal (r^K*(1-r)⁻¹)*B := by
  have hr₀ := (abs_nonneg a).trans ha
  let f (d : ℕ) : Ω → E := a^d • z (prev^[d] i)
  have he : (fun x ↦ ginibreCyclicGeometricWindow prev a K N (fun j ↦ z j x) i) =
      ∑ d ∈ Finset.Ico K N, f d := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine (eLpNorm_sum_le hp).trans ?_
  calc
    _ ≤ ∑ d ∈ Finset.Ico K N, ENNReal.ofReal (r^d)*B := by
      apply Finset.sum_le_sum
      intro d _
      unfold f
      rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_pow]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ha _)) (hz _)
    _ = ENNReal.ofReal (∑ d ∈ Finset.Ico K N, r^d)*B := by
      rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
      exact fun _ _ ↦ pow_nonneg hr₀ _
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (sum_pow_ginibreCausalTail_le hr₀ hr K N)) le_rfl

end NHBandPoisson
