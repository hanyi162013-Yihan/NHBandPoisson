module

public import PeriodicBands.GreedyDeficitProcess
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Iterating the deficit contraction on independent, nonidentical row laws

The conditional rejection bound is explicit. Actual row geometry must supply
it before this generic process estimate is applied to Lemma C.7.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def GreedyConditionalRejectionBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (k : ℕ) (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool) (p : ℝ) : Prop :=
  ∀ n, ∀ᵐ h ∂Measure.pi (fun j : Fin n => μ j.val),
    (μ n).real {z | bad n h z = true} ≤ p ^ greedyDeficitState k bad n h

theorem greedy_potential_expectation_step {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool)
    (hBad : ∀ n, Measurable (fun z : (Fin n → Ω) × Ω => bad n z.1 z.2))
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : 1 ≤ t) (htp : t * p < 1)
    (hReject : GreedyConditionalRejectionBound μ k bad p) (n : ℕ) :
    (∫ x, greedyDeficitPotential p t (greedyDeficitState k bad (n + 1) x)
      ∂Measure.pi (fun j : Fin (n + 1) => μ j.val)) ≤
      (1 / t) * ∫ h, greedyDeficitPotential p t (greedyDeficitState k bad n h)
        ∂Measure.pi (fun j : Fin n => μ j.val) := by
  classical
  let R := greedyDeficitState k bad n
  let F : (Fin n → Ω) × Ω → ℝ := fun z => greedyDeficitPotential p t
    (if bad n z.1 z.2 then R z.1 else R z.1 - 1)
  have hRMeas := greedyDeficitState_measurable k bad hBad n
  have hFMeas : Measurable F := by
    apply (measurable_of_countable (greedyDeficitPotential p t)).comp
    apply Measurable.ite (measurableSet_eq_fun (hBad n) measurable_const)
    · exact hRMeas.comp measurable_fst
    · exact (measurable_of_countable (fun d : ℕ => d - 1)).comp (hRMeas.comp measurable_fst)
  have hNextInt := greedyDeficitState_potential_integrable μ k bad hBad hp0 hp1 ht htp (n + 1)
  have hCurrentInt := greedyDeficitState_potential_integrable μ k bad hBad hp0 hp1 ht htp n
  have hMP := prefixLastPair_measurePreserving μ n
  have hJoint : Integrable F ((Measure.pi (fun j : Fin n => μ j.val)).prod (μ n)) := by
    apply (hMP.integrable_comp hFMeas.aestronglyMeasurable).mp
    exact hNextInt
  have hSection : ∀ᵐ h ∂Measure.pi (fun j : Fin n => μ j.val),
      (∫ z, F (h, z) ∂μ n) ≤ (1 / t) * greedyDeficitPotential p t (R h) := by
    filter_upwards [hReject n] with h hh
    let E : Set Ω := {z | bad n h z = true}
    have hE : MeasurableSet E := measurableSet_eq_fun
      ((hBad n).comp (measurable_const.prodMk measurable_id)) measurable_const
    have hStep := greedy_deficit_probability_step (μ n) E hE hp0 hp1
      (zero_lt_one.trans_le ht) htp (R h) hh
    have hFn : (fun z => F (h, z)) = E.piecewise (fun _ => greedyDeficitPotential p t (R h))
        (fun _ => greedyDeficitPotential p t (R h - 1)) := by
      funext z
      cases hb : bad n h z <;> simp [F, E, hb]
    rw [hFn]
    exact hStep.2
  calc
    _ = ∫ z, F z ∂((Measure.pi (fun j : Fin n => μ j.val)).prod (μ n)) :=
      prefixLastPair_integral μ n F hFMeas.aestronglyMeasurable
    _ = ∫ h, ∫ z, F (h, z) ∂μ n ∂Measure.pi (fun j : Fin n => μ j.val) := integral_prod F hJoint
    _ ≤ ∫ h, (1 / t) * greedyDeficitPotential p t (R h) ∂Measure.pi (fun j : Fin n => μ j.val) :=
      integral_mono_ae hJoint.integral_prod_left (hCurrentInt.const_mul _) hSection
    _ = _ := integral_const_mul _ _

theorem greedy_potential_expectation_iterated {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool)
    (hBad : ∀ n, Measurable (fun z : (Fin n → Ω) × Ω => bad n z.1 z.2))
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : 1 ≤ t) (htp : t * p < 1)
    (hReject : GreedyConditionalRejectionBound μ k bad p) (n : ℕ) :
    (∫ x, greedyDeficitPotential p t (greedyDeficitState k bad n x)
      ∂Measure.pi (fun j : Fin n => μ j.val)) ≤ (1 / t) ^ n * greedyDeficitPotential p t k := by
  induction n with
  | zero => simp [greedyDeficitState]
  | succ n ih =>
    apply (greedy_potential_expectation_step μ k bad hBad hp0 hp1 ht htp hReject n).trans
    apply (mul_le_mul_of_nonneg_left ih (by have := zero_lt_one.trans_le ht; positivity)).trans_eq
    rw [pow_succ]
    ring

end PeriodicBands
