module

public import NHBandPoisson.PoissonLineSwitchLocality
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Evaluation on a measurable fiber is measurable for a locally
finite real-valued measure kernel. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measurable_measure_real_fiber_of_locallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure ℝ} (hM : Measurable M) (hFinite : ∀ p, IsLocallyFiniteMeasure (M p))
    {B : Set (Ω × ℝ)} (hB : MeasurableSet B) :
    Measurable (fun p ↦ M p (Prod.mk p ⁻¹' B)) := by
  let K (n : ℕ) : Set ℝ := Icc (-(n:ℝ)) n
  let κ (n : ℕ) : Kernel Ω ℝ :=
    ⟨fun p ↦ (M p).restrict (K n),(measurable_restrict_measure measurableSet_Icc).comp hM⟩
  have hκ (n : ℕ) (p : Ω) : IsFiniteMeasure (κ n p) := by
    have := hFinite p
    constructor
    change ((M p).restrict (K n)) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  have hF (n : ℕ) : Measurable (fun p ↦ κ n p (Prod.mk p ⁻¹' B)) :=
    Kernel.measurable_kernel_prodMk_left_of_finite hB (hκ n)
  have hMono : Monotone K := by
    intro i j h
    exact Icc_subset_Icc (neg_le_neg (by exact_mod_cast h)) (by exact_mod_cast h)
  have hCover : (⋃ n, K n) = univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,⟨by linarith [neg_abs_le t],(le_abs_self t).trans hn.le⟩⟩
  have hEq (p : Ω) : M p (Prod.mk p ⁻¹' B) = ⨆ n, κ n p (Prod.mk p ⁻¹' B) := by
    let S := Prod.mk p ⁻¹' B
    have hS : MeasurableSet S := measurable_prodMk_left hB
    change M p S = ⨆ n, (M p).restrict (K n) S
    simp_rw [Measure.restrict_apply hS]
    have hMono' : Monotone (fun n ↦ S ∩ K n) := fun _ _ h ↦ inter_subset_inter_right _ (hMono h)
    rw [← hMono'.measure_iUnion,← inter_iUnion,hCover,inter_univ]
  simp_rw [hEq]
  exact Measurable.iSup hF

end NHBandPoisson
