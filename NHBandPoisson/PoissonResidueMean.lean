module

public import NHBandPoisson.PoissonResidueWindow

/-! Summing the area test over independent paths in Section 7.3.
No independence between the ring and its restrictions is used here. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix

namespace NHBandPoisson

variable {W L : ℕ}

namespace OpenPathPartition

def poissonLeafArea (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (z : ℂ) (t R : ℝ)
    (j : P.Leaf) (X : BandMatrix W L) : ℝ≥0∞ :=
  ∑ i ∈ core j,∫⁻ u in ball (0:ℂ) (R+1),P.poissonLeafColumn j i z t X u

theorem measurable_poissonLeafArea (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (z : ℂ) (t R : ℝ)
    (j : P.Leaf) : Measurable (P.poissonLeafArea core z t R j) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (P.measurable_poissonLeafColumn j i z t).lintegral_prod_right

/-- An upper bound for the number of paths with an isolated unmatched good pole. -/
def poissonMissBound (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (z : ℂ) (t R ρ c : ℝ)
    (X : BandMatrix W L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi*ρ*t*Real.sqrt 3*c^2*W)⁻¹ * ∑ j,P.poissonLeafArea core z t R j X

theorem measurable_poissonMissBound (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (z : ℂ) (t R ρ c : ℝ) :
    Measurable (P.poissonMissBound core z t R ρ c) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ P.measurable_poissonLeafArea core z t R j)

theorem card_misses_le_poissonMissBound (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (X : BandMatrix W L)
    {z : ℂ} {t R ρ c : ℝ} (hW : 0<W) (ht : 0<t) (hρ : 0<ρ) (hρ' : ρ≤1) (hc : 0<c)
    (S : Finset P.Leaf)
    (hS : ∀ j∈S,PoissonCoreMiss X (P.leafMatrix (cutPeriodicWrap X) j) (core j) z t R ρ c W) :
    (S.card:ℝ≥0∞)≤P.poissonMissBound core z t R ρ c X := by
  let A := Real.pi*ρ*t*Real.sqrt 3*c^2*W
  have hA : 0<A := by unfold A; positivity
  have h : ∑ _j ∈ S,ENNReal.ofReal A ≤ ∑ j,P.poissonLeafArea core z t R j X := by
    refine (Finset.sum_le_sum (s:=S) (f:=fun _ ↦ ENNReal.ofReal A)
      (g:=fun j ↦ P.poissonLeafArea core z t R j X) ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
    exact fun j hj ↦ poissonCoreMiss_area_le hW X _ (P.leafSiteEmbedding W j) (core j)
      ht hρ hρ' hc (Nat.cast_nonneg _) (hS j hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0≤ENNReal.ofReal A⁻¹ from bot_le))
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm,← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hA.ne',ENNReal.ofReal_one,mul_one]

theorem lintegral_poissonLeafArea_le (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (z : ℂ) (t R : ℝ)
    (j : P.Leaf) {E : ℝ} (hCol : ∀ i∈core j,∀ u∈ball (0:ℂ) (R+1),
      (∫⁻ X,P.poissonLeafColumn j i z t X u ∂matrixLaw W L)≤ENNReal.ofReal E) :
    (∫⁻ X,P.poissonLeafArea core z t R j X ∂matrixLaw W L) ≤
      ((P.leafLength j*W:ℕ):ℝ≥0∞)*(ENNReal.ofReal E*volume (ball (0:ℂ) (R+1))) := by
  unfold poissonLeafArea
  rw [lintegral_finsetSum _ fun i _ ↦ (P.measurable_poissonLeafColumn j i z t).lintegral_prod_right]
  refine (Finset.sum_le_sum (g:=fun _ ↦ ENNReal.ofReal E*volume (ball (0:ℂ) (R+1))) ?_).trans ?_
  · intro i hi
    rw [lintegral_lintegral_swap (P.measurable_poissonLeafColumn j i z t).aemeasurable,
      ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball (hCol i hi)
  · rw [Finset.sum_const,nsmul_eq_mul]
    have hj : (core j).card≤P.leafLength j*W := by
      simpa only [Site,Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ (core j)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (bot_le)

theorem lintegral_poissonMissBound_le (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (z : ℂ) (t R ρ c : ℝ)
    {E : ℝ} (hE : 0≤E) (hCol : ∀ j,∀ i∈core j,∀ u∈ball (0:ℂ) (R+1),
      (∫⁻ X,P.poissonLeafColumn j i z t X u ∂matrixLaw W L)≤ENNReal.ofReal E) :
    (∫⁻ X,P.poissonMissBound core z t R ρ c X ∂matrixLaw W L) ≤
      ENNReal.ofReal ((Real.pi*ρ*t*Real.sqrt 3*c^2*W)⁻¹*
        (((W*L:ℕ):ℝ)*(E*volume.real (ball (0:ℂ) (R+1))))) := by
  unfold poissonMissBound
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun j _ ↦ P.measurable_poissonLeafArea core z t R j,
    ENNReal.ofReal_mul' (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul hE,ENNReal.ofReal_natCast,ofReal_measureReal measure_ball_lt_top.ne]
  apply mul_le_mul_of_nonneg_left _ (bot_le)
  refine (Finset.sum_le_sum fun j _ ↦ P.lintegral_poissonLeafArea_le core z t R j (hCol j)).trans_eq ?_
  rw [← Finset.sum_mul,← Nat.cast_sum,← Finset.sum_mul,P.sum_leafLength,Nat.mul_comm L]

end OpenPathPartition

end NHBandPoisson
