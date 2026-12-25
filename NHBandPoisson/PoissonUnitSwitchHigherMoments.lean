module

public import NHBandPoisson.PoissonUnitSwitchSquareTail

/-! The uniform exponential moment gives a uniform bound for every
fixed absolute moment of the centered unit switch count. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

def centeredPoissonUnitSwitchCount (a : ℝ) (p : State) : ℝ :=
  (poissonUnitSwitchCount a p:ℝ)-4/Real.pi

theorem measurable_centeredPoissonUnitSwitchCount (a : ℝ) :
    Measurable (centeredPoissonUnitSwitchCount a) :=
  (measurable_real_poissonUnitSwitchCount a).sub_const _

theorem integral_centeredPoissonUnitSwitchCount (a : ℝ) :
    (∫ p, centeredPoissonUnitSwitchCount a p ∂law) = 0 := by
  unfold centeredPoissonUnitSwitchCount
  rw [integral_sub ((memLp_real_poissonUnitSwitchCount a).integrable (by norm_num)) (integrable_const _),
    integral_poissonUnitSwitchCount,integral_const,probReal_univ,one_smul,sub_self]

private theorem abs_centeredPoissonUnitSwitchCount_pow_le (m : ℕ) (a : ℝ) (p : State) :
    |centeredPoissonUnitSwitchCount a p|^m ≤
      (m.factorial:ℝ)*(32:ℝ)^m*Real.exp ((4/Real.pi)/32)*
        Real.exp ((poissonUnitSwitchCount a p:ℝ)/32) := by
  let x := (poissonUnitSwitchCount a p:ℝ)
  let L := 4/Real.pi
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  have hB : |x-L| ≤ x+L := by
    calc
      _ ≤ |x|+|L| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-L)
      _ = _ := by rw [abs_of_nonneg hx,abs_of_nonneg hL]
  have hi := Real.pow_div_factorial_le_exp (x:=(x+L)/32) (by positivity) m
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hP := (div_le_iff₀ hf).mp hi
  change |x-L|^m ≤ _
  calc
    _ ≤ (x+L)^m := pow_le_pow_left₀ (abs_nonneg _) hB m
    _ = ((x+L)/32)^m * (32:ℝ)^m := by rw [div_pow]; field_simp
    _ ≤ (Real.exp ((x+L)/32)*(m.factorial:ℝ))*(32:ℝ)^m :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by
      rw [add_div,Real.exp_add]
      change Real.exp (x/32)*Real.exp (L/32)*(m.factorial:ℝ)*(32:ℝ)^m =
        (m.factorial:ℝ)*(32:ℝ)^m*Real.exp (L/32)*Real.exp (x/32)
      ring

theorem integrable_abs_centeredPoissonUnitSwitchCount_pow (m : ℕ) (a : ℝ) :
    Integrable (fun p ↦ |centeredPoissonUnitSwitchCount a p|^m) law := by
  refine ((integrable_exp_poissonUnitSwitchCount a).const_mul
    ((m.factorial:ℝ)*(32:ℝ)^m*Real.exp ((4/Real.pi)/32))).mono'
      (((continuous_abs.measurable.comp (measurable_centeredPoissonUnitSwitchCount a)).pow_const m).aestronglyMeasurable) ?_
  exact ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact abs_centeredPoissonUnitSwitchCount_pow_le m a p

theorem exists_integral_abs_centeredPoissonUnitSwitchCount_pow_le (m : ℕ) :
    ∃ C > (0:ℝ), ∀ a : ℝ, (∫ p, |centeredPoissonUnitSwitchCount a p|^m ∂law) ≤ C := by
  let D := (m.factorial:ℝ)*(32:ℝ)^m*Real.exp ((4/Real.pi)/32)
  let M := ∫ p, Real.exp ((poissonUnitSwitchCount 0 p:ℝ)/32) ∂law
  have hD : 0 ≤ D := by unfold D; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ Real.exp_nonneg _
  refine ⟨D*M+1,by positivity,fun a ↦ ?_⟩
  calc
    _ ≤ ∫ p, D*Real.exp ((poissonUnitSwitchCount a p:ℝ)/32) ∂law :=
      integral_mono (integrable_abs_centeredPoissonUnitSwitchCount_pow m a)
        ((integrable_exp_poissonUnitSwitchCount a).const_mul D)
        (abs_centeredPoissonUnitSwitchCount_pow_le m a)
    _ = D*M := by rw [integral_const_mul,integral_exp_poissonUnitSwitchCount_eq]
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

end NHBandPoisson.PlanarPoissonSample
