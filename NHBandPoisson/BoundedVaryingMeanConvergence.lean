module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Bounded random errors whose positive tails vanish also vanish
in mean, even when the underlying probability spaces vary. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_integral_of_bounded_nonnegative_tails_zero
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)]
    (μ : ∀ n,Measure (X n)) [∀ n,IsProbabilityMeasure (μ n)]
    (F : ∀ n,X n→ℝ) (hF : ∀ n,Measurable (F n)) (B : ℝ)
    (hRange : ∀ n x,0≤F n x ∧ F n x≤B)
    (hTail : ∀ ε>0,Tendsto (fun n ↦ μ n {x | ε≤F n x}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,F n x ∂μ n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S n := {x : X n | ε/2≤F n x}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const (hF n)
  have hR : Tendsto (fun n ↦ (μ n).real (S n)) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hTail (ε/2) (half_pos hε))
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero,S] using h
  have hR' : Tendsto (fun n ↦ B*(μ n).real (S n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul B
  filter_upwards [hR'.eventually_lt_const (half_pos hε)] with n hn
  have hI : Integrable (F n) (μ n) :=
    (integrable_const B).mono' (hF n).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hRange n x).1]
      exact (hRange n x).2)
  have hInd : Integrable ((S n).indicator (fun _ ↦ B)) (μ n) :=
    (integrable_const B).indicator (hS n)
  have hLe : (∫ x,F n x ∂μ n)≤ε/2+B*(μ n).real (S n) := by
    calc
      _ ≤ ∫ x,ε/2+(S n).indicator (fun _ ↦ B) x ∂μ n := by
        apply integral_mono hI ((integrable_const _).add hInd)
        intro x
        change F n x≤ε/2+(S n).indicator (fun _ ↦ B) x
        by_cases hx : x∈S n
        · rw [indicator_of_mem hx]
          exact (hRange n x).2.trans (le_add_of_nonneg_left (half_pos hε).le)
        · rw [indicator_of_notMem hx,add_zero]
          exact (lt_of_not_ge hx).le
      _ = _ := by
        rw [integral_add (integrable_const _) hInd,integral_const,probReal_univ,one_smul,
          integral_indicator (hS n),setIntegral_const,smul_eq_mul,mul_comm B]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x ↦ (hRange n x).1)]
  exact hLe.trans_lt ((add_lt_add_right hn _).trans_eq (add_halves ε))

end NHBandPoisson
