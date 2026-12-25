module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A common reference event and a reverse square-root comparison
give a uniform positive lower bound on nonnegative expectations. -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson

theorem exists_pos_integral_lower_of_reverse_sqrt_comparison
    {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsFiniteMeasure Q]
    {g : X → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    (hPos : 0 < Q {x | 0 < g x}) {C : ℝ} (hC : 0 < C) :
    ∃ c > (0:ℝ), ∀ (R : Measure X) [IsFiniteMeasure R],
      Integrable g R →
      (∀ E : Set X, MeasurableSet E → Q.real E ≤ C*Real.sqrt (R.real E)) →
      c ≤ ∫ x, g x ∂R := by
  let A (n : ℕ) : Set X := {x | 1/((n:ℝ)+1) < g x}
  have he : {x | 0 < g x} = ⋃ n, A n := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,A]
    exact ⟨exists_nat_one_div_lt, fun ⟨n,hn⟩ ↦ (by positivity : (0:ℝ)<1/((n:ℝ)+1)).trans hn⟩
  obtain ⟨n,hn⟩ : ∃ n, 0 < Q (A n) := by
    by_contra! h
    apply hPos.ne'
    rw [he,measure_iUnion_null_iff]
    exact fun n ↦ (h n).antisymm zero_le
  let d : ℝ := 1/((n:ℝ)+1)
  let c := d*(Q.real (A n)/C)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hQ : 0 < Q.real (A n) := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  refine ⟨c,mul_pos hd (sq_pos_of_pos (div_pos hQ hC)),?_⟩
  intro R _ hInt hComp
  have hA : MeasurableSet (A n) := measurableSet_lt measurable_const hg
  have hSqrt := (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hComp (A n) hA)
  have hM := pow_le_pow_left₀ (div_pos hQ hC).le hSqrt 2
  rw [Real.sq_sqrt measureReal_nonneg] at hM
  have hI : Integrable ((A n).indicator fun _ : X ↦ d) R := (integrable_const _).indicator hA
  have hB := integral_mono hI hInt (fun x ↦ by
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx]
      exact hx.le
    · rw [indicator_of_notMem hx]
      exact hg₀ x)
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_comm] at hB
  exact (mul_le_mul_of_nonneg_left hM hd.le).trans hB

end NHBandPoisson
