module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Uniform power moments are preserved by finite algebraic operations
and measure-preserving changes of variables. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ}

structure UniformPowerIntegralBounds (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  bound : ∀ p : ℕ, ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ i,
    (∫⁻ x, ENNReal.ofReal (|X i x|^p) ∂μ i)≤C

namespace UniformPowerIntegralBounds

theorem abs_add_pow_le (a b : ℝ) (p : ℕ) :
    |a+b|^p≤(2:ℝ)^p*(|a|^p+|b|^p) := by
  have h₀ : |a+b|^p≤(|a|+|b|)^p :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _
  have h (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (hle : u≤v) :
      (u+v)^p≤(2:ℝ)^p*(u^p+v^p) := by
    have h' : u+v≤2*v := by linarith
    calc
      _ ≤ (2*v)^p := pow_le_pow_left₀ (add_nonneg hu hv) h' p
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hu _)) (by positivity)
  apply h₀.trans
  rcases le_total |a| |b| with hab | hab
  · exact h _ _ (abs_nonneg _) (abs_nonneg _) hab
  · simpa only [add_comm] using h |b| |a| (abs_nonneg _) (abs_nonneg _) hab

theorem mono (hY : UniformPowerIntegralBounds μ Y) (hX : ∀ i, Measurable (X i))
    (h : ∀ i x, |X i x|≤|Y i x|) : UniformPowerIntegralBounds μ X := by
  refine ⟨hX,fun p ↦ ?_⟩
  obtain ⟨C,hC,hBound⟩ := hY.bound p
  exact ⟨C,hC,fun i ↦ (lintegral_mono fun x ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (h i x) p)).trans (hBound i)⟩

theorem const [∀ i, IsProbabilityMeasure (μ i)] (c : ℝ) :
    UniformPowerIntegralBounds μ (fun _ _ ↦ c) := by
  refine ⟨fun _ ↦ measurable_const,fun p ↦ ⟨ENNReal.ofReal (|c|^p),ENNReal.ofReal_ne_top,?_⟩⟩
  intro i
  simp only [lintegral_const,measure_univ,mul_one,le_refl]

theorem add (hX : UniformPowerIntegralBounds μ X) (hY : UniformPowerIntegralBounds μ Y) :
    UniformPowerIntegralBounds μ (fun i x ↦ X i x+Y i x) := by
  refine ⟨fun i ↦ (hX.measurable i).add (hY.measurable i),fun p ↦ ?_⟩
  obtain ⟨A,hA,hA'⟩ := hX.bound p
  obtain ⟨B,hB,hB'⟩ := hY.bound p
  let c := ENNReal.ofReal ((2:ℝ)^p)
  refine ⟨c*(A+B),ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hA,hB⟩),?_⟩
  intro i
  let u (x : Ω i) := |X i x|^p
  let v (x : Ω i) := |Y i x|^p
  have hu : Measurable u := (continuous_abs.measurable.comp (hX.measurable i)).pow_const p
  have hv : Measurable v := (continuous_abs.measurable.comp (hY.measurable i)).pow_const p
  calc
    _ ≤ ∫⁻ x, c*(ENNReal.ofReal (u x)+ENNReal.ofReal (v x)) ∂μ i := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (|X i x+Y i x|^p)≤c*(ENNReal.ofReal (u x)+ENNReal.ofReal (v x))
      unfold c
      rw [← ENNReal.ofReal_add (by unfold u; positivity) (by unfold v; positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (abs_add_pow_le _ _ _)
    _ = c*((∫⁻ x, ENNReal.ofReal (u x) ∂μ i)+(∫⁻ x, ENNReal.ofReal (v x) ∂μ i)) := by
      have huv : Measurable (fun x : Ω i ↦ ENNReal.ofReal (u x)+ENNReal.ofReal (v x)) :=
        hu.ennreal_ofReal.add hv.ennreal_ofReal
      rw [lintegral_const_mul _ huv,lintegral_add_left hu.ennreal_ofReal]
    _ ≤ _ := mul_le_mul_right (add_le_add (hA' i) (hB' i)) _

theorem mul (hX : UniformPowerIntegralBounds μ X) (hY : UniformPowerIntegralBounds μ Y) :
    UniformPowerIntegralBounds μ (fun i x ↦ X i x*Y i x) := by
  refine ⟨fun i ↦ (hX.measurable i).mul (hY.measurable i),fun p ↦ ?_⟩
  obtain ⟨A,hA,hA'⟩ := hX.bound (p*2)
  obtain ⟨B,hB,hB'⟩ := hY.bound (p*2)
  refine ⟨A+B,ENNReal.add_ne_top.mpr ⟨hA,hB⟩,?_⟩
  intro i
  let u (x : Ω i) := |X i x|^(p*2)
  let v (x : Ω i) := |Y i x|^(p*2)
  have hu : Measurable u := (continuous_abs.measurable.comp (hX.measurable i)).pow_const _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (u x)+ENNReal.ofReal (v x) ∂μ i := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (|X i x*Y i x|^p)≤ENNReal.ofReal (u x)+ENNReal.ofReal (v x)
      rw [← ENNReal.ofReal_add (by unfold u; positivity) (by unfold v; positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold u v
      rw [abs_mul,mul_pow,pow_mul,pow_mul]
      nlinarith only [sq_nonneg (|X i x|^p-|Y i x|^p),sq_nonneg (|X i x|^p),
        sq_nonneg (|Y i x|^p)]
    _ ≤ _ := by rw [lintegral_add_left hu.ennreal_ofReal]; exact add_le_add (hA' i) (hB' i)

theorem pow (hX : UniformPowerIntegralBounds μ X) (r : ℕ) :
    UniformPowerIntegralBounds μ (fun i x ↦ X i x^r) := by
  refine ⟨fun i ↦ (hX.measurable i).pow_const r,fun p ↦ ?_⟩
  obtain ⟨A,hA,hA'⟩ := hX.bound (r*p)
  exact ⟨A,hA,fun i ↦ by simpa only [abs_pow,← pow_mul] using hA' i⟩

theorem finset_sum [∀ i, IsProbabilityMeasure (μ i)] {J : Type*}
    (s : Finset J) (f : J → ∀ i, Ω i → ℝ)
    (h : ∀ j ∈ s, UniformPowerIntegralBounds μ (f j)) :
    UniformPowerIntegralBounds μ (fun i x ↦ ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (UniformPowerIntegralBounds.const (μ:=μ) 0)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun l hl ↦ h l (Finset.mem_insert_of_mem hl)))

theorem of_even [∀ i, IsProbabilityMeasure (μ i)] (hX : ∀ i, Measurable (X i))
    (hBound : ∀ p : ℕ, ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ i,
      (∫⁻ x, ENNReal.ofReal (|X i x|^((p+1)*2)) ∂μ i)≤C) :
    UniformPowerIntegralBounds μ X := by
  refine ⟨hX,fun p ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := hBound p
  refine ⟨1+C,ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hC⟩,?_⟩
  intro i
  calc
    _ ≤ ∫⁻ x, 1+ENNReal.ofReal (|X i x|^((p+1)*2)) ∂μ i := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (|X i x|^p)≤1+ENNReal.ofReal (|X i x|^((p+1)*2))
      rcases le_or_gt |X i x| 1 with hSmall | hLarge
      · exact ((ENNReal.ofReal_le_ofReal
          ((pow_le_pow_left₀ (abs_nonneg _) hSmall p).trans_eq (one_pow _))).trans_eq
            ENNReal.ofReal_one).trans (le_add_right le_rfl)
      · have leExp : p≤(p+1)*2 := by omega
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hLarge.le leExp)).trans
          (le_add_left le_rfl)
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add_right (h i) 1

theorem comp {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)] {μ' : ∀ i, Measure (Ω' i)}
    (hX : UniformPowerIntegralBounds μ X) (T : ∀ i, Ω' i → Ω i)
    (hT : ∀ i, MeasurePreserving (T i) (μ' i) (μ i)) :
    UniformPowerIntegralBounds μ' (fun i x ↦ X i (T i x)) := by
  refine ⟨fun i ↦ (hX.measurable i).comp (hT i).measurable,fun p ↦ ?_⟩
  obtain ⟨A,hA,hA'⟩ := hX.bound p
  refine ⟨A,hA,fun i ↦ ?_⟩
  have hF : Measurable (fun x ↦ ENNReal.ofReal (|X i x|^p)) :=
    ((continuous_abs.measurable.comp (hX.measurable i)).pow_const p).ennreal_ofReal
  rw [(hT i).lintegral_comp hF]
  exact hA' i

end UniformPowerIntegralBounds

end NHBandPoisson
