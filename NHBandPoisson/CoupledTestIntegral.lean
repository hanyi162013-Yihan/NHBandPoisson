module

public import NHBandPoisson.FiniteFamilyMatchingContinuousTest
public import NHBandPoisson.PointStateMatchingCoupling
public import NHBandPoisson.PlanarPoissonWindowState
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Estimates for comparing bounded tests on matched point configurations. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

theorem abs_integral_sub_le_of_coupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure (X×Y)) [IsProbabilityMeasure γ] {f : X → ℝ} {g : Y → ℝ}
    (hf : Measurable f) (hg : Measurable g) {M η : ℝ} (hη : 0≤η)
    (hF : ∀ x,‖f x‖≤M) (hG : ∀ y,‖g y‖≤M)
    {E : Set (X×Y)} (hE : MeasurableSet E)
    (hAgree : ∀ p∉E,|f p.1-g p.2|≤η) :
    |(∫ x,f x ∂γ.map Prod.fst)-(∫ y,g y ∂γ.map Prod.snd)|≤η+(2*M)*γ.real E := by
  have hf' : Integrable (fun p : X×Y ↦ f p.1) γ :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable M (ae_of_all _ fun p ↦ hF p.1)
  have hg' : Integrable (fun p : X×Y ↦ g p.2) γ :=
    Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable M (ae_of_all _ fun p ↦ hG p.2)
  rw [integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,← integral_sub hf' hg',← Real.norm_eq_abs]
  have hI : Integrable (fun p ↦ η+(2*M)*E.indicator (1:X×Y→ℝ) p) γ :=
    (integrable_const _).add (((integrable_const _).indicator hE).const_mul _)
  have hBound : ∀ p : X×Y,‖f p.1-g p.2‖≤η+(2*M)*E.indicator (1:X×Y→ℝ) p := by
    intro p
    by_cases hp : p∈E
    · rw [indicator_of_mem hp,Pi.one_apply,mul_one]
      nlinarith only [norm_sub_le (f p.1) (g p.2),hF p.1,hG p.2,hη]
    · rw [Real.norm_eq_abs,indicator_of_notMem hp,mul_zero,add_zero]
      exact hAgree p hp
  have h := norm_integral_le_of_norm_le hI (ae_of_all _ hBound)
  convert h using 1
  rw [integral_add (integrable_const _) (((integrable_const _).indicator hE).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_indicator_one hE]

namespace FinitePlanarPoisson

theorem measure_configuration_univ (p : State) : (configuration p).measure univ = p.1 := by
  rw [measure_configuration,Measure.finsetSum_apply]
  simp

theorem windowState_activeMarks_mem {J : Type*} [Fintype J] {B : Set ℂ} (hB : MeasurableSet B)
    (x : J → ℂ) (j : ℕ) (hj : j∈Finset.range (windowState B x).1) :
    (windowState B x).2 j∈B := by
  apply activeMarks_mem_of_compl_measure_zero (windowState B x) _ j hj
  rw [measure_configuration_windowState_eq_restrict B hB,Measure.restrict_apply hB.compl,
    compl_inter_self,measure_empty]

end FinitePlanarPoisson

namespace PlanarPoissonSample

theorem boundedWindowState_activeMarks_mem (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hBK : B⊆ball (0:ℂ) k) (x : State) (j : ℕ)
    (hj : j∈Finset.range (boundedWindowState k B x).1) :
    (boundedWindowState k B x).2 j∈B := by
  apply activeMarks_mem_of_compl_measure_zero (boundedWindowState k B x) _ j hj
  rw [configuration_boundedWindowState k hB hBK]
  change ((atoms x).restrict B) Bᶜ=0
  rw [Measure.restrict_apply hB.compl,compl_inter_self,measure_empty]

theorem measureReal_boundedWindowState_count_exceeds (k M : ℕ)
    {B : Set ℂ} (hB : MeasurableSet B) (hBK : B⊆ball (0:ℂ) k) :
    law.real {x | M < (boundedWindowState k B x).1} ≤ volume.real B/(M+1:ℝ) := by
  let L : ℝ≥0∞ := (M+1:ℕ)
  have hL₀ : L≠0 := by simp [L]
  have hL₁ : L≠∞ := ENNReal.natCast_ne_top _
  have hBFin : (volume : Measure ℂ) B ≠ ∞ :=
    measure_ne_top_of_subset (hBK.trans ball_subset_closedBall) (isCompact_closedBall _ _).measure_lt_top.ne
  have hM := meas_ge_le_lintegral_div (μ:=law) (measurable_atoms_apply hB).aemeasurable hL₀ hL₁
  rw [lintegral_atoms_apply hB] at hM
  have hCross : {x | M < (boundedWindowState k B x).1} ⊆ {x | L≤atoms x B} := by
    intro x hx
    have hX := FinitePlanarPoisson.measure_configuration_univ (boundedWindowState k B x)
    rw [configuration_boundedWindowState k hB hBK] at hX
    change (atoms x).restrict B univ = _ at hX
    rw [Measure.restrict_apply_univ] at hX
    change L≤atoms x B
    rw [hX]
    change (((M+1:ℕ):ℝ≥0∞) ≤ ((boundedWindowState k B x).1:ℝ≥0∞))
    exact_mod_cast (Nat.succ_le_iff.mpr hx)
  have hFin : volume B/L≠∞ := ENNReal.div_ne_top hBFin hL₀
  have h := ENNReal.toReal_mono hFin ((measure_mono hCross).trans hM)
  have hToReal : L.toReal=(M:ℝ)+1 := by
    change (((M+1:ℕ):ℝ≥0∞).toReal)=(M:ℝ)+1
    rw [ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one]
  rw [ENNReal.toReal_div,hToReal] at h
  exact h

end PlanarPoissonSample

end NHBandPoisson
