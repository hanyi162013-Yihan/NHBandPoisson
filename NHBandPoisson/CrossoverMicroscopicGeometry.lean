module

public import NHBandPoisson.CrossoverMixedSourceEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A bounded microscopic displacement stays in the bulk and obeys
the scaled energy bounds with constants linear in its radius. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

def crossoverMicroscopicTestPoint (L W : ℝ) (a u : ℂ) : ℂ :=
  a+(((Real.sqrt (L*W))⁻¹:ℝ):ℂ)*u

theorem tendsto_crossoverMicroscopicTestPoint
    (L W : ℕ→ℝ) (hL : ∀ n,1≤L n) (hW : Tendsto W atTop atTop)
    (a u : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    {R : ℝ} (hR : 0≤R) (hu : ∀ n,‖u n‖≤R) :
    Tendsto (fun n ↦ crossoverMicroscopicTestPoint (L n) (W n) (a n) (u n)) atTop (𝓝 a₀) := by
  have hN : Tendsto (fun n ↦ L n*W n) atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [hW.eventually_ge_atTop 0] with n hn
      exact le_mul_of_one_le_left hn (hL n)) hW
  have hInv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hε : Tendsto (fun n ↦ (Real.sqrt (L n*W n))⁻¹*R) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul] using hInv.mul_const R
  have hShift : Tendsto (fun n ↦ (((Real.sqrt (L n*W n))⁻¹:ℝ):ℂ)*u n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
    · exact Eventually.of_forall fun n ↦ norm_nonneg _
    · exact Eventually.of_forall fun n ↦ by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hu n) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  simpa only [crossoverMicroscopicTestPoint,add_zero] using ha.add hShift

theorem crossoverMicroscopicTestPoint_scaled_bounds
    {L W T B R : ℝ} (hL : 0<L) (hW : 0<W) (hT : L/W≤T)
    (a u : ℂ) (ha : ‖a‖≤B) (hu : ‖u‖≤R) (hWide : R^2/W≤1) :
    let z := crossoverMicroscopicTestPoint L W a u
    L*|‖z‖^2-‖a‖^2|≤2*B*Real.sqrt T*R+1 ∧ L*‖z-a‖≤Real.sqrt T*R := by
  intro z
  let ε := (Real.sqrt (L*W))⁻¹
  have hε : 0≤ε := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hT' := Real.sqrt_le_sqrt hT
  have hR : 0≤R := (norm_nonneg _).trans hu
  have hB : 0≤B := (norm_nonneg _).trans ha
  constructor
  · refine (crossover_mixedSource_testEnergy_scaled_gap_le hL hW a u hu).trans ?_
    exact add_le_add (by gcongr) hWide
  · change L*‖a+(ε:ℂ)*u-a‖≤_
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hε,← mul_assoc,
      crossover_microscopic_scale hL hW]
    exact mul_le_mul hT' hu (norm_nonneg _) (Real.sqrt_nonneg _)

/-- An eventual bound uniform over a ball follows from the bound on
every sequence of points in the ball. -/
theorem eventually_atTop_forall_of_sequences {X : Type*} {S : Set X}
    (hS : S.Nonempty) (P : ℕ→X→Prop)
    (h : ∀ u : ℕ→X, (∀ n,u n∈S) → ∀ᶠ n in atTop,P n (u n)) :
    ∀ᶠ n in atTop,∀ x∈S,P n x := by
  classical
  obtain ⟨x₀,hx₀⟩ := hS
  let u (n : ℕ) : X := if hn : ∃ x∈S,¬P n x then Classical.choose hn else x₀
  have hu (n : ℕ) : u n∈S := by
    unfold u
    split_ifs with hn
    · exact (Classical.choose_spec hn).1
    · exact hx₀
  filter_upwards [h u hu] with n hn
  intro x hx
  by_contra hn'
  have hBad : ∃ x∈S,¬P n x := ⟨x,hx,hn'⟩
  rw [show u n=Classical.choose hBad by simp only [u,dite_eq_left hBad]] at hn
  exact (Classical.choose_spec hBad).2 hn

end NHBandPoisson
