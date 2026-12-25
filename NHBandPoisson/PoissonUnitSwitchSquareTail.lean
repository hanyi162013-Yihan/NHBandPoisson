module

public import NHBandPoisson.PoissonUnitSwitchCountMoments

/-! Exponentially small upper tails also control the squared error
from clipping the number of switches in a unit window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem integrable_exp_poissonUnitSwitchCount (a : ℝ) :
    Integrable (fun p ↦ Real.exp ((poissonUnitSwitchCount a p:ℝ)/32)) law := by
  let f (p : State) := Real.exp ((poissonUnitSwitchCount a p:ℝ)/32)
  have hf : Measurable f := Real.continuous_exp.measurable.comp
    ((measurable_real_poissonUnitSwitchCount a).div_const _)
  refine ⟨hf.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ Real.exp_nonneg _)]
  exact lintegral_poissonUnitSwitchCount_exp_lt_top a

theorem integral_exp_poissonUnitSwitchCount_eq (a : ℝ) :
    (∫ p, Real.exp ((poissonUnitSwitchCount a p:ℝ)/32) ∂law) =
      ∫ p, Real.exp ((poissonUnitSwitchCount 0 p:ℝ)/32) ∂law := by
  let f (n : ℕ) := Real.exp ((n:ℝ)/32)
  have hf : Measurable f := Measurable.of_discrete
  change (∫ p, f (poissonUnitSwitchCount a p) ∂law) =
    ∫ p, f (poissonUnitSwitchCount 0 p) ∂law
  rw [← integral_map (measurable_poissonUnitSwitchCount a).aemeasurable hf.aestronglyMeasurable,
    map_law_poissonUnitSwitchCount,← map_law_poissonUnitSwitchCount 0,
    integral_map (measurable_poissonUnitSwitchCount 0).aemeasurable hf.aestronglyMeasurable]

def poissonUnitSwitchSquareTail (a : ℝ) (K : ℕ) (p : State) : ℝ :=
  {p | K < poissonUnitSwitchCount a p}.indicator (fun p ↦ (poissonUnitSwitchCount a p:ℝ)^2) p

theorem measurable_poissonUnitSwitchSquareTail (a : ℝ) (K : ℕ) :
    Measurable (poissonUnitSwitchSquareTail a K) :=
  ((measurable_real_poissonUnitSwitchCount a).pow_const _).indicator
    (measurableSet_lt measurable_const (measurable_poissonUnitSwitchCount a))

theorem integrable_poissonUnitSwitchSquareTail (a : ℝ) (K : ℕ) :
    Integrable (poissonUnitSwitchSquareTail a K) law :=
  ((memLp_two_iff_integrable_sq (measurable_real_poissonUnitSwitchCount a).aestronglyMeasurable).mp
    (memLp_real_poissonUnitSwitchCount a)).indicator
      (measurableSet_lt measurable_const (measurable_poissonUnitSwitchCount a))

theorem exists_integral_poissonUnitSwitchSquareTail_le :
    ∃ C > (0:ℝ), ∀ a : ℝ, ∀ K : ℕ,
      (∫ p, poissonUnitSwitchSquareTail a K p ∂law) ≤ C*Real.exp (-(K:ℝ)/64) := by
  let E := ∫ p, Real.exp ((poissonUnitSwitchCount 0 p:ℝ)/32) ∂law
  have hE : 0 ≤ E := integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  refine ⟨16384*E+1,by linarith,?_⟩
  intro a K
  let F (x : State) := Real.exp ((poissonUnitSwitchCount a x:ℝ)/32)
  let c := (16384:ℝ)*Real.exp (-(K:ℝ)/64)
  have hBound : ∀ p, poissonUnitSwitchSquareTail a K p ≤ c*F p := by
    intro p
    let x : ℝ := poissonUnitSwitchCount a p
    have hx : 0 ≤ x := Nat.cast_nonneg _
    by_cases hp : K < poissonUnitSwitchCount a p
    · unfold poissonUnitSwitchSquareTail
      rw [indicator_of_mem (show p ∈ {p | K < poissonUnitSwitchCount a p} from hp)]
      change x^2 ≤ c*F p
      have hxK : (K:ℝ) ≤ x := by
        change (K:ℝ) ≤ (poissonUnitSwitchCount a p:ℝ)
        exact_mod_cast hp.le
      have hSquare : x^2 ≤ 16384*Real.exp (x/64) := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ x/128)
          (show x/128 ≤ Real.exp (x/128) by linarith [Real.add_one_le_exp (x/128)]) 2
        rw [pow_two (Real.exp (x/128)),← Real.exp_add,show x/128+x/128=x/64 by ring] at h
        nlinarith only [h]
      refine hSquare.trans ?_
      dsimp [c,F]
      rw [mul_assoc,← Real.exp_add]
      gcongr
      change x/64 ≤ -(K:ℝ)/64+x/32
      linarith
    · have h : p ∉ {p | K < poissonUnitSwitchCount a p} := hp
      rw [poissonUnitSwitchSquareTail,indicator_of_notMem h]
      dsimp [c,F]
      positivity
  calc
    _ ≤ ∫ p, c*F p ∂law := integral_mono (integrable_poissonUnitSwitchSquareTail _ _)
      ((integrable_exp_poissonUnitSwitchCount a).const_mul c) hBound
    _ = c*E := by
      unfold F E
      rw [integral_const_mul,integral_exp_poissonUnitSwitchCount_eq a]
    _ ≤ _ := by dsimp [c]; nlinarith [Real.exp_nonneg (-(K:ℝ)/64)]

end NHBandPoisson.PlanarPoissonSample
