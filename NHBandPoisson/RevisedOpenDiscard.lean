module

public import NHBandPoisson.RevisedOpenUncut

/-! Smooth cutoff errors are bounded by discarded nonnegative
coefficient weights. The enlarged marked integral is controlled
directly by the uncut integral on the full space. -/

@[expose] public noncomputable section

open MeasureTheory Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W M n : ℕ} {A : Finset (Fin (n+1))} {R : Fin (n+1) → ℝ}
  {ν : Measure (Position n)} {j : Insertion n} {s : Set (Position n)}

def inside (W : ℕ) (A : Finset (Fin (n+1))) (R : Fin (n+1) → ℝ) (j : Insertion n) :=
  weighted W A j (fun ω ↦ sharp OpenAdjacent (raw W ω).m R)

def discarded (W : ℕ) (A : Finset (Fin (n+1))) (R : Fin (n+1) → ℝ) (j : Insertion n)
    (s : Set (Position n)) (ω : Position n) :=
  uncut W A j ω - s.indicator (inside W A R j) ω

theorem measurable_inside (j : Insertion n) : Measurable (inside W A R j) :=
  measurable_weighted _ measurable_sharp

theorem measurable_discarded (hs : MeasurableSet s) : Measurable (discarded W A R j s) :=
  (measurable_uncut _).sub ((measurable_inside _).indicator hs)

theorem inside_le {ω : Position n} (hμ : ∀ i,0<ω.2.1 i) :
    0 ≤ inside W A R j ω ∧ inside W A R j ω≤uncut W A j ω := by
  refine ⟨functional_nonneg (sharp_nonneg _ _ _) (poly_nonneg j hμ),
    functional_mono_cutoff ?_ (poly_nonneg j hμ)⟩
  intro B
  simp only [sharp]
  split <;> simp

theorem cutoff_sandwich (hM : 0<M) {ω : Position n} (hμ : ∀ i,0<ω.2.1 i) :
    inside W A R j ω ≤ smoothed W M A R j ω ∧ smoothed W M A R j ω ≤ uncut W A j ω := by
  refine ⟨functional_mono_cutoff ?_ (poly_nonneg j hμ),
    functional_mono_cutoff (fun _ ↦ (cutoff_unit hM _).2) (poly_nonneg j hμ)⟩
  intro B
  change sharp OpenAdjacent (raw W ω).m R B≤cutoff OpenAdjacent M (raw W ω).m R B
  unfold sharp
  split
  · next h => exact (cutoff_one hM h).ge
  · exact (cutoff_unit hM B).1

theorem integral_dominated {f g : Position n → ℝ}
    (hf : Integrable f ν) (hg : Measurable g)
    (h : ∀ᵐ ω ∂ν,0≤g ω ∧ g ω≤f ω) (_hs : MeasurableSet s) :
    Integrable g ν ∧ (∫ ω in s,g ω ∂ν)≤∫ ω,f ω ∂ν := by
  have hi : Integrable g ν := by
    refine hf.mono' hg.aestronglyMeasurable ?_
    filter_upwards [h] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  refine ⟨hi,(setIntegral_le_integral hi (h.mono fun _ hω ↦ hω.1)).trans
    (integral_mono_ae hi hf (h.mono fun _ hω ↦ hω.2))⟩

theorem plus_bound (i : Fin (n+1)) (hμ : ∀ᵐ ω ∂ν,∀ i,0<ω.2.1 i)
    (hi : Integrable (uncut W A (some i)) ν) (hs : MeasurableSet s) :
    Integrable (fun ω ↦ (sample W M R ω).markPlus i) (ν.restrict s) ∧
    (∫ ω in s,(sample W M R ω).markPlus i ∂ν) ≤ ∫ ω,uncut W A (some i) ω ∂ν := by
  have he (ω : Position n) : (sample W M R ω).markPlus i=inside W A (outer M R) (some i) ω := by
    rw [inside,weighted,functional_sharp]
    rfl
  have h := integral_dominated hi (measurable_plus (M:=M) (R:=R) i)
    (hμ.mono fun ω hω ↦ by rw [he]; exact inside_le hω) hs
  exact ⟨h.1.restrict,h.2⟩

theorem discard_integral (hM : 0<M) (hμ : ∀ᵐ ω ∂ν,∀ i,0<ω.2.1 i)
    (hi : Integrable (uncut W A j) ν) (hs : MeasurableSet s) :
    Integrable (discarded W A R j s) ν ∧
    |(∫ ω,uncut W A j ω ∂ν)-(∫ ω in s,smoothed W M A R j ω ∂ν)| ≤
      ∫ ω,discarded W A R j s ω ∂ν := by
  have h₀ := integral_dominated hi (measurable_inside (A:=A) (W:=W) (R:=R) j)
    (hμ.mono fun _ hω ↦ inside_le hω) hs
  have h₁ := integral_dominated hi (measurable_smoothed (A:=A) (W:=W) (M:=M) (R:=R) j)
    (hμ.mono fun _ hω ↦ ⟨(inside_le hω).1.trans (cutoff_sandwich hM hω).1,
      (cutoff_sandwich hM hω).2⟩) hs
  have hcmp : (∫ ω in s,inside W A R j ω ∂ν)≤∫ ω in s,smoothed W M A R j ω ∂ν :=
    integral_mono_ae h₀.1.restrict h₁.1.restrict
      (ae_restrict_of_ae (hμ.mono fun _ hω ↦ (cutoff_sandwich hM hω).1))
  refine ⟨hi.sub (h₀.1.indicator hs),?_⟩
  unfold discarded
  rw [abs_of_nonneg (sub_nonneg.mpr h₁.2),integral_sub hi (h₀.1.indicator hs),integral_indicator hs]
  exact sub_le_sub_left hcmp _

end NHBandPoisson.RevisedOpen
