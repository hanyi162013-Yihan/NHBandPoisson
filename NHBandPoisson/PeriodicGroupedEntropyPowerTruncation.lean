module

public import NHBandPoisson.PeriodicGroupedScoreReadout
public import NHBandPoisson.PeriodicFullEntropyReadout
public import NHBandPoisson.PeriodicGroupedScoreTruncation
public import NHBandPoisson.EigenlineSiteEntropyPowerLimit

/-! Both entropy and power score errors are controlled by the mass
outside the same periodic rank collar. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {I X : Type*} [Fintype I]
variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
local notation "Index" => Fin (Fintype.card (Site (W + 1) L))

omit [Fintype I] in
theorem abs_centeredSphericalEntropyPowerCoordinate_le (p : I → ℕ) (n : ℕ) (i : Option I)
    (u : Fin (n + 1) → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) :
    |centeredSphericalEntropyPowerCoordinate p n i u| ≤
      4 * (((n + 1 : ℕ) : ℝ)) ^ (entropyPowerWeightOrder p i + 2) := by
  cases i with
  | none => exact abs_centeredSphericalEntropyFluctuation_le n u hu
  | some i =>
    let w := (((n + 1 : ℕ) : ℝ))
    have hw : 1 ≤ w := by dsimp [w]; exact_mod_cast (show 1 ≤ n + 1 by omega)
    calc
      _ ≤ 2 * w ^ (p i + 1) := abs_centeredSphericalPowerCoordinate_le n (p i) u
        (fun j ↦ (hu j).1) (fun j ↦ (hu j).2)
      _ ≤ 4 * w ^ (p i + 1) := mul_le_mul_of_nonneg_right (by norm_num)
        (pow_nonneg (zero_le_one.trans hw) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by
        change p i + 1 ≤ p i + 2
        omega)) (by norm_num)

set_option maxHeartbeats 1800000 in
theorem abs_periodicGroupedEntropyPower_sub_neighborhood_le
    (R : FullAnchorInput (W + 1) L → X) (p : I → ℕ) (g : Option I → Fin k)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (x : FullAnchorInput (W + 1) L) (i : Option I) (hPower : entropyPowerWeightOrder p i ≠ 0)
    {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r x (g i)).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r x).2 (g i)))
    {η : ℝ} (_hη : 0 ≤ η)
    (hTail : 1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r x).2 (g i)) radius,
      blockMass v b) :
    |(periodicGroupedFullScoreObservation R (entropyPowerWeightOrder p) g
        (centeredSphericalEntropyPowerFluctuation p W) left s z r x).2 i -
      (periodicGroupedNeighborhoodScoreObservation R (entropyPowerWeightOrder p) g
        (centeredSphericalEntropyPowerFluctuation p W) left s z r radius x).2 i| ≤
      4 * (((W + 1 : ℕ) : ℝ)) ^ (entropyPowerWeightOrder p i + 2) * η *
        ((L : ℝ) ^ (entropyPowerWeightOrder p i) + (L : ℝ) ^ (2 * entropyPowerWeightOrder p i)) := by
  exact abs_periodicGroupedScore_sub_neighborhood_le R (entropyPowerWeightOrder p) g
    (centeredSphericalEntropyPowerFluctuation p W) left s z r x i hPower _ (by positivity)
    (abs_centeredSphericalEntropyPowerCoordinate_le p W i) hRadius hv hPos hP hMax hTail

end NHBandPoisson
