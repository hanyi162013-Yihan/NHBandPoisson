module

public import NHBandPoisson.WeakConvergenceVaryingReadout
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A real observation with a constant weak limit converges to that
constant in probability, including for varying sampling laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measureReal_abs_sub_gt_of_map_const
    {X : Type*} [MeasurableSpace X] (P : ℕ → ProbabilityMeasure X)
    (F : ℕ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (Q : ProbabilityMeasure X) (a : ℝ)
    (h : Tendsto (fun n ↦ (P n).map (F n)) atTop (𝓝 (Q.map (fun _ ↦ a))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n : Measure X).real {x | ε < |F n x-a|}) atTop (𝓝 0) := by
  let S : Set ℝ := {x | ε ≤ |x-a|}
  have hS : IsClosed S := isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  have hDir : (Q.map (fun _ ↦ a) : Measure ℝ) S = 0 := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_const,measure_univ,one_smul,
      Measure.dirac_apply' _ hS.measurableSet]
    have ha : a ∉ S := by
      change ¬ ε ≤ |a-a|
      rwa [sub_self,abs_zero,not_le]
    exact Set.indicator_of_notMem ha _
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hS
  rw [hDir] at hl
  apply tendsto_order.mpr
  constructor
  · exact fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg
  · intro b hb
    filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt (ENNReal.ofReal_pos.mpr hb))] with n hn
    let R := ((P n).map (F n) : Measure ℝ)
    have hSub : {x | ε < |F n x-a|} ⊆ (F n) ⁻¹' S := fun x hx ↦
      show ε ≤ |F n x-a| from le_of_lt (show ε < |F n x-a| from hx)
    have hMass : (P n : Measure X).real ((F n) ⁻¹' S) = R.real S := by
      change _ = ((P n : Measure X).map (F n)).real S
      exact (map_measureReal_apply (hF n) hS.measurableSet).symm
    have hSmall : R.real S < b :=
      ((ENNReal.toReal_lt_toReal (measure_ne_top R S) ENNReal.ofReal_ne_top).mpr hn).trans_eq
        (ENNReal.toReal_ofReal hb.le)
    exact ((measureReal_mono hSub).trans_eq hMass).trans_lt hSmall

theorem tendsto_measureReal_abs_sub_gt_of_trans
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F G H : ∀ n, Ω n → ℝ)
    (hFG : ∀ ε > (0:ℝ), Tendsto (fun n ↦ (P n).real {x | ε < |F n x-G n x|}) atTop (𝓝 0))
    (hGH : ∀ ε > (0:ℝ), Tendsto (fun n ↦ (P n).real {x | ε < |G n x-H n x|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {x | ε < |F n x-H n x|}) atTop (𝓝 0) := by
  have h := (hFG (ε/2) (half_pos hε)).add (hGH (ε/2) (half_pos hε))
  rw [add_zero] at h
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h
  let S : Set (Ω n) := {x | ε/2 < |F n x-G n x|}
  let T : Set (Ω n) := {x | ε/2 < |G n x-H n x|}
  have hSub : {x | ε < |F n x-H n x|} ⊆ S ∪ T := by
    intro x hx
    by_contra h
    have hS : |F n x-G n x| ≤ ε/2 := le_of_not_gt fun hs ↦ h (Or.inl hs)
    have hT : |G n x-H n x| ≤ ε/2 := le_of_not_gt fun ht ↦ h (Or.inr ht)
    have h₁ := abs_sub_le (F n x) (G n x) (H n x)
    change ε < |F n x-H n x| at hx
    linarith only [hS,hT,h₁,hx]
  exact (measureReal_mono hSub).trans (measureReal_union_le S T)

end NHBandPoisson
