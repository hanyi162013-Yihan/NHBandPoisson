module

public import PeriodicBands.FairSubsetConcentration
public import PeriodicBands.ComplexCoefficientProjection

/-! # Complex fair sums and fair choices between arbitrary separated complex pairs -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

def complexSampledMass {ι : Type*} [Fintype ι] (a : ι → ℂ) (ε : ι → Bool) : ℂ :=
  ∑ i, a i * (EllipticLaw.bernoulliBit (ε i) : ℂ)

theorem complex_sampled_mass_projection {ι : Type*} [Fintype ι]
    (b : Bool) (a : ι → ℂ) (ε : ι → Bool) (u : ℂ) :
    complexProjection b (complexSampledMass a ε - u) =
      EllipticLaw.sampledMass (fun i => complexProjection b (a i)) ε - complexProjection b u := by
  cases b <;> simp [complexProjection, complexSampledMass, EllipticLaw.sampledMass]

theorem fair_projection_count_comparison {n m : ℕ} (hCount : n ≤ 2 * m) :
    Real.sqrt 2 / Real.sqrt (m + 1) ≤ 2 / Real.sqrt (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hCount' : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (by omega : n + 1 ≤ 2 * (m + 1))
  have hRoot := Real.sqrt_le_sqrt hCount'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hRoot
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_pos.mpr hn)).mpr
  have hTwo : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  calc
    Real.sqrt 2 * Real.sqrt (n + 1) ≤ Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (m + 1)) :=
      mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg 2)
    _ = 2 * Real.sqrt (m + 1) := by rw [← mul_assoc, ← pow_two, hTwo]

theorem complex_fair_sampled_mass_subset_small_ball {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (s : Finset ι) {β : ℝ} {u : ℂ} (hβ : 0 < β)
    (ha : ∀ i ∈ s, β ≤ ‖a i‖) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ε | ‖complexSampledMass a ε - u‖ < β / 4} ≤ 2 / Real.sqrt (s.card + 1) := by
  obtain ⟨b, t, hts, hCard, hProj⟩ := complex_coefficients_common_projection a s ha
  have hReal := fair_sampled_mass_subset_small_ball (fun i => complexProjection b (a i)) t
    (u := complexProjection b u) (by positivity : 0 < β / 2) hProj
  have hSub : {ε | ‖complexSampledMass a ε - u‖ < β / 4} ⊆
      {ε | |EllipticLaw.sampledMass (fun i => complexProjection b (a i)) ε - complexProjection b u| < (β / 2) / 2} := by
    intro ε hε
    have h := complexProjection_abs_le_norm b (complexSampledMass a ε - u)
    rw [complex_sampled_mass_projection] at h
    change ‖complexSampledMass a ε - u‖ < β / 4 at hε
    change |EllipticLaw.sampledMass (fun i => complexProjection b (a i)) ε - complexProjection b u| < (β / 2) / 2
    linarith
  exact (measureReal_mono (μ := EllipticLaw.subsetSamplingMeasure fairChoiceParameter)
    (h₂ := measure_ne_top _ _) hSub).trans (hReal.trans (fair_projection_count_comparison hCard))

theorem complex_pair_sum_affine {ι : Type*} [Fintype ι]
    (a xpos xneg : ι → ℂ) (ε : ι → Bool) :
    (∑ i, a i * (if ε i then xpos i else xneg i)) =
      (∑ i, a i * xneg i) + complexSampledMass (fun i => a i * (xpos i - xneg i)) ε := by
  simp only [complexSampledMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases he : ε i <;> simp [EllipticLaw.bernoulliBit, he] <;> ring

theorem complex_fair_pair_subset_small_ball {ι : Type*} [Fintype ι]
    (a xpos xneg : ι → ℂ) (s : Finset ι) {β δ : ℝ} {u : ℂ}
    (hβ : 0 < β) (hδ : 0 < δ) (ha : ∀ i ∈ s, β ≤ ‖a i‖)
    (hSep : ∀ i ∈ s, δ ≤ ‖xpos i - xneg i‖) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ε | ‖(∑ i, a i * (if ε i then xpos i else xneg i)) - u‖ < β * δ / 4} ≤
      2 / Real.sqrt (s.card + 1) := by
  have hInc (i : ι) (hi : i ∈ s) : β * δ ≤ ‖a i * (xpos i - xneg i)‖ := by
    rw [norm_mul]
    exact mul_le_mul (ha i hi) (hSep i hi) hδ.le (norm_nonneg _)
  have h := complex_fair_sampled_mass_subset_small_ball (fun i => a i * (xpos i - xneg i)) s
    (u := u - ∑ i, a i * xneg i) (mul_pos hβ hδ) hInc
  have hSet : {ε | ‖(∑ i, a i * (if ε i then xpos i else xneg i)) - u‖ < β * δ / 4} =
      {ε | ‖complexSampledMass (fun i => a i * (xpos i - xneg i)) ε - (u - ∑ i, a i * xneg i)‖ < β * δ / 4} := by
    ext ε
    simp only [Set.mem_setOf_eq, complex_pair_sum_affine]
    congr 2
    ring
  rw [hSet]
  exact h

end PeriodicBands
