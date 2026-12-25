module

public import NHBandPoisson.PoissonUnitSwitchSquareTail

/-! The maximum of the normalized unit-window counts has a uniform
inverse-fourth tail over all integer observation lengths. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

private theorem exists_integrable_poissonUnitSwitchCount_pow_four_and_le :
    ∃ B ≥ (0:ℝ), ∀ a : ℝ,
      Integrable (fun p ↦ (poissonUnitSwitchCount a p:ℝ)^4) law ∧
      (∫ p, (poissonUnitSwitchCount a p:ℝ)^4 ∂law) ≤ B := by
  let D := (24:ℝ)*32^4
  let E := ∫ p, Real.exp ((poissonUnitSwitchCount 0 p:ℝ)/32) ∂law
  have hD : 0 ≤ D := by unfold D; positivity
  have hE : 0 ≤ E := integral_nonneg fun _ ↦ Real.exp_nonneg _
  refine ⟨D*E,mul_nonneg hD hE,fun a ↦ ?_⟩
  have hBound (p : State) :
      (poissonUnitSwitchCount a p:ℝ)^4 ≤ D*Real.exp ((poissonUnitSwitchCount a p:ℝ)/32) := by
    let x := (poissonUnitSwitchCount a p:ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have h := Real.pow_div_factorial_le_exp (x:=x/32) (by positivity) 4
    have h' := (div_le_iff₀ (by norm_num : (0:ℝ) < (4:ℕ).factorial)).mp h
    rw [div_pow] at h'
    have h'' := (div_le_iff₀ (by norm_num : (0:ℝ) < 32^4)).mp h'
    change x^4 ≤ D*Real.exp (x/32)
    norm_num [D,Nat.factorial] at h'' ⊢
    linarith
  have hI : Integrable (fun p ↦ (poissonUnitSwitchCount a p:ℝ)^4) law := by
    refine ((integrable_exp_poissonUnitSwitchCount a).const_mul D).mono'
      (((measurable_real_poissonUnitSwitchCount a).pow_const 4).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hBound p
  refine ⟨hI,(integral_mono hI ((integrable_exp_poissonUnitSwitchCount a).const_mul D) hBound).trans_eq ?_⟩
  rw [integral_const_mul,integral_exp_poissonUnitSwitchCount_eq a]

set_option maxHeartbeats 6000000 in
theorem exists_measureReal_poissonUnitSwitchCount_div_sqrt_gt_le :
    ∃ B ≥ (0:ℝ), ∀ (n : ℕ) (x : ℝ), 0 < x →
      law.real {p | ∃ j < n, x < (poissonUnitSwitchCount (j:ℝ) p:ℝ)/Real.sqrt (n:ℝ)} ≤ B/x^4 := by
  obtain ⟨B,hB,hMom⟩ := exists_integrable_poissonUnitSwitchCount_pow_four_and_le
  refine ⟨B,hB,fun n x hx ↦ ?_⟩
  let E (i : Fin n) := {p | x < (poissonUnitSwitchCount (i.val:ℝ) p:ℝ)/Real.sqrt (n:ℝ)}
  have he : {p : State | ∃ j < n, x < (poissonUnitSwitchCount (j:ℝ) p:ℝ)/Real.sqrt (n:ℝ)} = ⋃ i, E i := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,E]
    exact ⟨fun ⟨j,hj,h⟩ ↦ ⟨⟨j,hj⟩,h⟩,fun ⟨i,h⟩ ↦ ⟨i.val,i.isLt,h⟩⟩
  rw [he]
  by_cases hn : n = 0
  · subst n
    simp only [iUnion_of_empty,measureReal_empty]
    positivity
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  let d := (x*Real.sqrt (n:ℝ))^4
  have hd : 0 < d := by unfold d; positivity
  have hE (i : Fin n) : law.real (E i) ≤ B/d := by
    let Z (p : State) := (poissonUnitSwitchCount (i.val:ℝ) p:ℝ)^4
    have hZ : 0 ≤ᵐ[law] Z := ae_of_all _ fun _ ↦ by unfold Z; positivity
    have hS : E i ⊆ {p | d ≤ Z p} := by
      intro p hp
      change x < (poissonUnitSwitchCount (i.val:ℝ) p:ℝ)/Real.sqrt (n:ℝ) at hp
      exact pow_le_pow_left₀ (by positivity) ((lt_div_iff₀ (Real.sqrt_pos_of_pos hn₀)).mp hp).le 4
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hS) hd.le).trans
      ((mul_meas_ge_le_integral_of_nonneg hZ (hMom _).1 d).trans (hMom _).2)
  refine (measureReal_iUnion_fintype_le E).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, B/d := Finset.sum_le_sum fun i _ ↦ hE i
    _ = (n:ℝ)*(B/d) := by simp
    _ = B/((n:ℝ)*x^4) := by
      have hs : (Real.sqrt (n:ℝ))^4 = (n:ℝ)^2 := by
        rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hn₀.le]
      unfold d
      rw [mul_pow,hs]
      field_simp
    _ ≤ B/x^4 := div_le_div_of_nonneg_left hB (by positivity)
      (le_mul_of_one_le_left (by positivity) hn₁)

end NHBandPoisson.PlanarPoissonSample
