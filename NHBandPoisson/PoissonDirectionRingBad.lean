module

public import NHBandPoisson.PoissonDirectionRingBeta
public import NHBandPoisson.PoissonDirectionRate

/-! Uniform bounds for the unmodified periodic ensemble. A union over all
blocks is taken before the missing row is tilted. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


def bad (n : ℕ) (q c : ℝ) : Set (RingIncrements n) :=
  {y | ∃ i, 1-c < tilt i q y}

theorem measurableSet_bad (n : ℕ) (q c : ℝ) : MeasurableSet (bad n q c) := by
  simp only [bad, ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (measurable_tilt i q)

theorem score_bad {δ L : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ η > 0, ∀ᶠ W : ℝ in atTop,
      ∀ {n : ℕ}, 2 ≤ n → ∀ q ∈ Icc 0 (1-δ),
      ∀ (μ : Measure (RingIncrements n)) [IsAddRightInvariant μ],
      ∀ H : RingIncrements n → ℝ, Measurable H →
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
        let base := μ.withDensity (gibbsWeight (fun _ ↦ q) W H)
        base (bad n q c) ≤ ENNReal.ofReal ((n:ℝ)*(2*Real.exp (-η*W))) * base univ := by
  obtain ⟨c,hc,ε,hε,hm⟩ := uniform_margin hδ hδ'
  let η : ℝ := ε^2/112
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨c,hc,η,hη,?_⟩
  filter_upwards [eventually_ge_atTop (4*L/ε),eventually_gt_atTop (0:ℝ)] with W hw hW
  intro n hn q hq μ hμ H hH hLip base
  have hDrift : 2*L/W ≤ ε/2 :=
    (div_le_iff₀ hW).mpr (by linarith [(div_le_iff₀ hε).mp hw])
  have hRoot : Real.sqrt (28*(η*W)/W) = ε/2 := by
    rw [show 28*(η*W)/W = (ε/2)^2 by unfold η; field_simp; ring,
      Real.sqrt_sq (by positivity)]
  let Q : Fin n → ℝ := fun _ ↦ q
  have hSet : bad n q c ⊆ {y | ∃ i, 2*L/W+Real.sqrt (28*(η*W)/W) <
      |centeredPeriodicScore Q y i|} := by
    rintro y ⟨i,hi⟩
    by_contra hs
    have hg (j : Fin n) : |centeredPeriodicScore Q y j| ≤ ε := by
      have hj : |centeredPeriodicScore Q y j| ≤ 2*L/W + Real.sqrt (28*(η*W)/W) :=
        le_of_not_gt (fun hh ↦ hs ⟨j,hh⟩)
      linarith only [hj,hRoot,hDrift]
    have h := hm Q (fun _ ↦ hq) y hg i
    change c ≤ 1-tilt i q y at h
    linarith
  have hTail := (lintegral_mono_set (f := gibbsWeight Q W H) hSet).trans
    (gibbs_centeredScore_maxTail_le (fun _ ↦ hq.1) (fun _ ↦ hq.2.trans (by linarith))
      hW hL hn μ hH hLip (mul_nonneg hη.le hW.le))
  unfold base
  rw [withDensity_apply _ (measurableSet_bad ..),withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]
  simpa only [neg_mul,mul_assoc] using hTail

end NHBandPoisson.DirectionRing

