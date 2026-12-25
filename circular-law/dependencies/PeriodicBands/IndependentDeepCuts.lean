module

public import PeriodicBands.NearZeroTailBounds
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Exact probabilities of independent deep-label packets

These are events in the original product law, with no replacement or density
hypothesis. The band-specific disjoint-cut geometry is a separate step.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def deepPacket (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i, ENNReal.ofReal t ≤ nearZeroLoss (x i)}

theorem deepPacket_measurable (k : ℕ) (t : ℝ) : MeasurableSet (deepPacket k t) := by
  simp only [deepPacket, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le measurable_const (nearZeroLoss_measurable.comp (measurable_pi_apply i))

theorem deepPacket_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin k => μ)) (deepPacket k t) = nearZeroTail μ t ^ k := by
  have hSet : deepPacket k t = Set.pi Set.univ (fun _ : Fin k => {x | ENNReal.ofReal t ≤ nearZeroLoss x}) := by
    ext x
    simp [deepPacket, Set.mem_pi]
  rw [hSet, Measure.pi_pi]
  simp only [nearZeroTail, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def noDeepPacket (M k : ℕ) (t : ℝ) : Set (Fin M → (Fin k → ℝ)) :=
  Set.pi Set.univ (fun _ => (deepPacket k t)ᶜ)

theorem noDeepPacket_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (M k : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin k => μ))) (noDeepPacket M k t) =
      (1 - nearZeroTail μ t ^ k) ^ M := by
  rw [noDeepPacket, Measure.pi_pi]
  have hOne : (Measure.pi (fun _ : Fin k => μ)) (deepPacket k t)ᶜ = 1 - nearZeroTail μ t ^ k := by
    rw [measure_compl (deepPacket_measurable k t), measure_univ, deepPacket_probability]
    exact measure_ne_top _ _
  simp only [hOne, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem noDeepPacket_real_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (M k : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin k => μ))).real (noDeepPacket M k t) =
      (1 - (nearZeroTail μ t).toReal ^ k) ^ M := by
  unfold Measure.real
  rw [noDeepPacket_probability, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (show nearZeroTail μ t ^ k ≤ 1 from by
      rw [← deepPacket_probability μ k t]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ) (by simp), ENNReal.toReal_one,
    ENNReal.toReal_pow]

theorem noDeepPacket_exponential_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (M k : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin k => μ))).real (noDeepPacket M k t) ≤
      Real.exp (-(M : ℝ) * (nearZeroTail μ t).toReal ^ k) := by
  rw [noDeepPacket_real_probability]
  have hp : (nearZeroTail μ t).toReal ^ k ≤ 1 := by
    have h : nearZeroTail μ t ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have h' := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) h
    apply pow_le_one₀ ENNReal.toReal_nonneg (by simpa using h')
  have hExp : 1 - (nearZeroTail μ t).toReal ^ k ≤ Real.exp (-(nearZeroTail μ t).toReal ^ k) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(nearZeroTail μ t).toReal ^ k)
  calc
    _ ≤ (Real.exp (-(nearZeroTail μ t).toReal ^ k)) ^ M := pow_le_pow_left₀ (sub_nonneg.mpr hp) hExp M
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end PeriodicBands
