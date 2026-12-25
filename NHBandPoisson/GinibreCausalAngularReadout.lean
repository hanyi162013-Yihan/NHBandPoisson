module

public import NHBandPoisson.GinibreCausalFilterWindow
public import NHBandPoisson.GinibreAngularMixedCubicLp
public import NHBandPoisson.GinibreIndependentWindow
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! A filtered cubic depends only on its past. Removing inputs at or
before a cut makes the later cubic independent of the earlier one. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k m : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "J" => Fin m

local instance : MeasurableAdd₂ M :=
  inferInstanceAs (MeasurableAdd₂ (Fin k → Fin k → ℂ))

local instance : MeasurableConstSMul ℝ M :=
  inferInstanceAs (MeasurableConstSMul ℝ (Fin k → Fin k → ℂ))

def ginibreLinePrevious (i : J) : J :=
  ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

theorem ginibreLinePrevious_le (i : J) : ginibreLinePrevious i ≤ i := Nat.sub_le _ _

def ginibreCausalAngularCubic (a : ℝ) (N : ℕ) (z : J → M) (i : J) : ℝ :=
  (ginibreAngularMixedCubic
    (ginibreCausalFilterWindow a 0 N z (ginibreLinePrevious i))
    (ginibreCausalFilterWindow a 0 N z i)).re

def ginibreCausalAngularCubicAfter (a : ℝ) (N cut : ℕ) (z : J → M) (i : J) : ℝ :=
  let F (j : J) := ginibreCausalFilterWindow a 0 (min (j.val+1-cut) N) z j
  (ginibreAngularMixedCubic (F (ginibreLinePrevious i)) (F i)).re

set_option maxHeartbeats 1000000 in
theorem measurable_ginibreAngularMixedCubic_re :
    Measurable (fun p : M × M ↦ (ginibreAngularMixedCubic p.1 p.2).re) := by
  have hf : Measurable (fun p : M × M ↦ p.1) := measurable_fst
  have hg : Measurable (fun p : M × M ↦ p.2) := measurable_snd
  have hmul {f g : M × M → M} (hF : Measurable f) (hG : Measurable g) :
      Measurable (fun p ↦ f p * g p) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ hF.eval_matrix.mul hG.eval_matrix
  have hpow {f : M × M → M} (hF : Measurable f) :
      Measurable (fun p ↦ f p ^ 2) := by simpa only [pow_two] using hmul hF hF
  have h := hmul hf (hpow hg)
  have h' := hmul (hpow hf) hg
  apply Complex.continuous_re.measurable.comp
  simp only [ginibreAngularMixedCubic,Matrix.trace,Matrix.diag]
  exact Finset.measurable_sum _ (fun (_ : Fin k) _ ↦ h.eval_matrix.sub h'.eval_matrix)

private theorem measurable_ginibreMatrixFilter (a : ℝ) (N : ℕ) (i : J) :
    Measurable (fun z : J → M ↦ ginibreCausalFilterWindow a 0 N z i) :=
  measurable_ginibreCausalFilterWindow (fun j (z : J → M) ↦ z j)
    (fun j ↦ measurable_pi_apply j) a 0 N i

private theorem measurable_ginibreMixedReadout {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → M} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun x ↦ (ginibreAngularMixedCubic (X x) (Y x)).re) := by
  change Measurable ((fun p : M × M ↦ (ginibreAngularMixedCubic p.1 p.2).re) ∘
    fun x ↦ (X x,Y x))
  exact measurable_ginibreAngularMixedCubic_re.comp (hX.prodMk hY)

set_option maxHeartbeats 1000000 in
theorem measurable_ginibreCausalAngularCubic (a : ℝ) (N : ℕ) (i : J) :
    Measurable (fun z : J → M ↦ ginibreCausalAngularCubic a N z i) := by
  let X : (J → M) → M := fun z ↦ ginibreCausalFilterWindow a 0 N z (ginibreLinePrevious i)
  let Y : (J → M) → M := fun z ↦ ginibreCausalFilterWindow a 0 N z i
  change Measurable (fun z : J → M ↦ (ginibreAngularMixedCubic (X z) (Y z)).re)
  exact measurable_ginibreMixedReadout
    (X:=X) (Y:=Y) (measurable_ginibreMatrixFilter a N _) (measurable_ginibreMatrixFilter a N i)

set_option maxHeartbeats 1000000 in
theorem measurable_ginibreCausalAngularCubicAfter (a : ℝ) (N cut : ℕ) (i : J) :
    Measurable (fun z : J → M ↦ ginibreCausalAngularCubicAfter a N cut z i) := by
  let F (j : J) : (J → M) → M := fun z ↦ ginibreCausalFilterWindow a 0 (min (j.val+1-cut) N) z j
  have h (j : J) : Measurable (F j) := measurable_ginibreMatrixFilter a _ j
  change Measurable (fun z : J → M ↦ (ginibreAngularMixedCubic (F (ginibreLinePrevious i) z) (F i z)).re)
  exact measurable_ginibreMixedReadout (X:=F (ginibreLinePrevious i)) (Y:=F i) (h _) (h i)

theorem integral_ginibreCausalAngularCubic_eq_zero {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (fun z : M ↦ -z) μ μ) (a : ℝ) (N : ℕ) (i : J) :
    (∫ z : J → M, ginibreCausalAngularCubic a N z i ∂Measure.pi (fun _ : J ↦ μ))=0 := by
  apply integral_ginibreOddProductReadout_eq_zero hμ
  intro z
  unfold ginibreCausalAngularCubic
  change (ginibreAngularMixedCubic
    (ginibreCausalFilterWindow a 0 N (fun j ↦ -z j) (ginibreLinePrevious i))
    (ginibreCausalFilterWindow a 0 N (fun j ↦ -z j) i)).re=_
  rw [ginibreCausalFilterWindow_neg,ginibreCausalFilterWindow_neg,ginibreAngularMixedCubic_neg_neg,Complex.neg_re]

theorem indepFun_ginibreCausalAngularCubic_after {μ : Measure M} [IsProbabilityMeasure μ]
    (a : ℝ) (N : ℕ) (i j : J) :
    IndepFun (fun z : J → M ↦ ginibreCausalAngularCubic a N z i)
      (fun z : J → M ↦ ginibreCausalAngularCubicAfter a N (i.val+1) z j)
      (Measure.pi (fun _ : J ↦ μ)) := by
  let s := (Finset.univ : Finset J).filter (· ≤ i)
  let t := (Finset.univ : Finset J).filter (i < ·)
  have hD : Disjoint s t := Finset.disjoint_left.mpr fun _ hs ht ↦
    (not_lt_of_ge (Finset.mem_filter.mp hs).2) (Finset.mem_filter.mp ht).2
  refine indepFun_ginibreReadouts_of_disjoint_windows s t hD
    (measurable_ginibreCausalAngularCubic _ _ _) (measurable_ginibreCausalAngularCubicAfter _ _ _ _) ?_ ?_
  · intro z w h
    have he (p : J) (hp : p ≤ i) : ginibreCausalFilterWindow a 0 N z p = ginibreCausalFilterWindow a 0 N w p :=
      ginibreCausalFilterWindow_eq_of_agree a 0 N p fun b hb _ ↦
        h b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.trans hp⟩)
    unfold ginibreCausalAngularCubic
    rw [he i le_rfl,he (ginibreLinePrevious i) (ginibreLinePrevious_le i)]
  · intro z w h
    let K (p : J) := min (p.val+1-(i.val+1)) N
    have he (p : J) : ginibreCausalFilterWindow a 0 (K p) z p=ginibreCausalFilterWindow a 0 (K p) w p := by
      apply ginibreCausalFilterWindow_eq_of_agree
      intro b hb hB
      have hb' : b.val ≤ p.val := hb
      have hK : K p ≤ p.val+1-(i.val+1) := min_le_left _ _
      have ht : i.val<b.val := by omega
      exact h b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
    change (ginibreAngularMixedCubic (ginibreCausalFilterWindow a 0 (K (ginibreLinePrevious j)) z _)
      (ginibreCausalFilterWindow a 0 (K j) z j)).re=_
    rw [he,he]
    rfl

end NHBandPoisson
