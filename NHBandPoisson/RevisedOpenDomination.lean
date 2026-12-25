module

public import NHBandPoisson.RevisedOpenScale

/-! The sharp marked-row cap controls the smaller smooth insertion.
The factor (1−q)⁻¹ is bounded on the restricted bulk. -/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [Fintype I] [DecidableEq I] {P : I → I → Prop} [DecidableRel P]

theorem functional_mono_cutoff {χ ψ : Table I → ℝ} (h : ∀ B, χ B ≤ ψ B)
    {a t : I → ℕ} {p : MvPolynomial I ℝ} (hp : Nonneg p) :
    functional P a t χ p ≤ functional P a t ψ p := by
  rw [p.as_sum,map_sum,map_sum]
  apply sum_le_sum
  intro d _
  rw [on_monomial,on_monomial]
  apply mul_le_mul_of_nonneg_left _ (hp d)
  exact sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h b) (tableWeight_pos _).le

omit [DecidableEq I] in
theorem cutoff_le_sharp {M : ℕ} {R : I → ℝ} {m : ℝ} (hM : 0 < M) (B : Table I) :
    cutoff P M m R B ≤ sharp P m (outer M R) B := by
  by_cases h : cutoff P M m R B = 0
  · rw [h]
    exact sharp_nonneg _ _ _ _
  have he : sharp P m (outer M R) B = 1 := by
    apply ite_eq_left
    intro i j hij
    exact (cutoff_support hM h i j hij).trans (by unfold outer; linarith)
  rw [he]
  exact (cutoff_unit hM B).2

variable {n W M L : ℕ} {R τ : Fin (n+1) → ℝ} {δ : ℝ}
  {ν : Measure (Position n)} {ω : Position n}

theorem sample_mark_le_plus (hM : 0 < M) (hδ : 0 < δ)
    (h : (sample W M R ω).Regular (active (n+1) L) δ (100/δ^2) τ
      (edgeScale (active (n+1) L) τ)) (i : Fin (n+1)) :
    (sample W M R ω).mark i ≤ (sample W M R ω).markPlus i := by
  let f := sample W M R ω
  have he := functional_mono_cutoff (P := OpenAdjacent) (a := f.a) (t := fun i ↦ f.a i - 1)
    (cutoff_le_sharp (P := OpenAdjacent) (m := f.m) (R := R) hM) (h.nonneg (active_interval _ _) hδ i)
  rw [functional_sharp] at he
  exact he

theorem mark_integrable (hM : 0 < M) (hδ : 0 < δ)
    (h : ∀ᵐ ω ∂ν, (sample W M R ω).Regular (active (n+1) L) δ (100/δ^2) τ
      (edgeScale (active (n+1) L) τ)) (i : Fin (n+1))
    (hmeas : AEStronglyMeasurable (fun ω ↦ (sample W M R ω).mark i) ν)
    (hp : Integrable (fun ω ↦ (sample W M R ω).markPlus i) ν) :
    Integrable (fun ω ↦ (sample W M R ω).mark i) ν := by
  refine hp.mono' hmeas ?_
  filter_upwards [h] with ω hω
  rw [Real.norm_of_nonneg (hω.mark_nonneg (active_interval _ _) hδ _)]
  exact sample_mark_le_plus hM hδ hω i

theorem target_integrable (hδ : 0 < δ)
    (h : ∀ᵐ ω ∂ν, (sample W M R ω).Regular (active (n+1) L) δ (100/δ^2) τ
      (edgeScale (active (n+1) L) τ))
    (hi : ∀ i, Integrable (fun ω ↦ (sample W M R ω).mark i) ν) :
    Integrable (fun ω ↦ (sample W M R ω).markedTarget) ν := by
  have hs := integrable_finsetSum univ (fun i _ ↦ hi i)
  refine (hs.div_const δ).mono' ?_ ?_
  · have hm : Measurable (fun ω : Position n ↦ (1:ℝ) - ‖ω.1‖^2) :=
      measurable_const.sub (measurable_fst.norm.pow_const 2)
    exact (hs.aestronglyMeasurable.aemeasurable.div hm.aemeasurable).aestronglyMeasurable
  · filter_upwards [h] with ω hω
    have hn := sum_nonneg (s := univ) (fun i _ ↦ hω.mark_nonneg (active_interval _ _) hδ i)
    rw [Fiber.markedTarget,Real.norm_of_nonneg (div_nonneg hn (hδ.le.trans hω.bulk))]
    exact div_le_div_of_nonneg_left hn hδ hω.bulk

end NHBandPoisson.RevisedOpen
