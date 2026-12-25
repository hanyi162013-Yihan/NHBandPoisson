module

public import PeriodicBands.OriginalScalarSubset
public import Mathlib.Analysis.Complex.Norm

/-! # Selecting a common real or imaginary projection of large coefficients -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands

def complexProjection (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

def complexLinearForm {ι : Type*} [Fintype ι] (a : ι → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ i, a i * (x i : ℂ)

theorem complexLinearForm_continuous {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    Continuous (complexLinearForm a) := by
  unfold complexLinearForm
  fun_prop

theorem complexProjection_abs_le_norm (b : Bool) (z : ℂ) : |complexProjection b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem complexProjection_linearForm {ι : Type*} [Fintype ι]
    (b : Bool) (a : ι → ℂ) (x : ι → ℝ) (u : ℂ) :
    complexProjection b (complexLinearForm a x - u) =
      realLinearForm (fun i => complexProjection b (a i)) x - complexProjection b u := by
  cases b <;> simp [complexProjection, complexLinearForm, realLinearForm]

theorem complex_coefficient_has_large_projection (z : ℂ) {β : ℝ} (hβ : β ≤ ‖z‖) :
    β / 2 ≤ |z.re| ∨ β / 2 ≤ |z.im| := by
  by_contra h
  push_neg at h
  have hNorm := Complex.norm_le_abs_re_add_abs_im z
  linarith

theorem complex_coefficients_common_projection {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (s : Finset ι) {β : ℝ} (ha : ∀ i ∈ s, β ≤ ‖a i‖) :
    ∃ b : Bool, ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ 2 * t.card ∧
      ∀ i ∈ t, β / 2 ≤ |complexProjection b (a i)| := by
  classical
  let sR := s.filter (fun i => β / 2 ≤ |(a i).re|)
  let sI := s.filter (fun i => β / 2 ≤ |(a i).im|)
  have hCover : s ⊆ sR ∪ sI := by
    intro i hi
    rcases complex_coefficient_has_large_projection (a i) (ha i hi) with hr | him
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, hr⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, him⟩))
  have hCard : s.card ≤ sR.card + sI.card :=
    (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  by_cases hR : s.card ≤ 2 * sR.card
  · exact ⟨true, sR, Finset.filter_subset _ _, hR, fun i hi => (Finset.mem_filter.mp hi).2⟩
  · exact ⟨false, sI, Finset.filter_subset _ _, by omega, fun i hi => (Finset.mem_filter.mp hi).2⟩

theorem sqrt_count_concentration_comparison {n m : ℕ} (hn : 0 < n) (hCount : n ≤ 2 * m)
    {C : ℝ} (hC : 0 ≤ C) : C / Real.sqrt m ≤ (2 * C) / Real.sqrt n := by
  have hm : 0 < m := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hCount' : (n : ℝ) ≤ 4 * m := by exact_mod_cast (by omega : n ≤ 4 * m)
  have hRoot := Real.sqrt_le_sqrt hCount'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hRoot
  norm_num at hRoot
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hmr) (Real.sqrt_pos.2 hnr)).2
  nlinarith [mul_le_mul_of_nonneg_left hRoot hC]

end PeriodicBands
