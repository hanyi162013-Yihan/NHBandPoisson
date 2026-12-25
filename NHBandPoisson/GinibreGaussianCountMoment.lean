module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A Gaussian upper tail for an integer count bounds fixed
exponential moments of its square. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem exists_lintegral_exp_sq_count_le {p : ℝ} (hp : 0≤p) {C : ℝ≥0∞} (hC : C≠⊤) :
    ∃ D : ℝ≥0∞, D≠⊤ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (_hμ : μ Set.univ≤1)
        (N : Ω → ℕ) (_hN : Measurable N) {a : ℝ}, 2*p+1≤a →
        (∀ j : ℕ, μ {x | j<N x}≤C*ENNReal.ofReal (Real.exp (-a*(j:ℝ)^2))) →
        (∫⁻ x, ENNReal.ofReal (Real.exp (p*(N x:ℝ)^2)) ∂μ)≤D := by
  let r := ENNReal.ofReal (Real.exp (-1))
  let S := C*ENNReal.ofReal (Real.exp (2*p))
  have hr : r<1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one,Real.exp_lt_one_iff]
    norm_num
  have hS : S≠⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  refine ⟨1+S*(1-r)⁻¹,ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.mul_ne_top hS
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')⟩,?_⟩
  intro Ω _ μ hμ N hN a ha hTail
  let E (j : ℕ) : Set Ω := {x | j<N x}
  let K (j : ℕ) := ENNReal.ofReal (Real.exp (p*((j+1:ℕ):ℝ)^2))
  let f (j : ℕ) := (E j).indicator (fun _ : Ω ↦ K j)
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const hN
  have hf (j : ℕ) : Measurable (f j) := measurable_const.indicator (hE j)
  have hDom (x : Ω) : ENNReal.ofReal (Real.exp (p*(N x:ℝ)^2))≤1+∑' j, f j x := by
    cases h : N x with
    | zero =>
      simp only [Nat.cast_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,Real.exp_zero,ENNReal.ofReal_one]
      exact le_self_add
    | succ j =>
      have hj : x∈E j := by change j<N x; omega
      change K j≤1+∑' j, f j x
      have he : f j x≤∑' a, f a x := ENNReal.le_tsum (f:=fun a ↦ f a x) j
      change (E j).indicator (fun _ : Ω ↦ K j) x≤_ at he
      rw [Set.indicator_of_mem hj] at he
      exact he.trans le_add_self
  have hTerm (j : ℕ) : (∫⁻ x, f j x ∂μ)≤S*r^j := by
    unfold f
    rw [lintegral_indicator_const (hE j),mul_comm (K j) (μ (E j))]
    have hTail' := mul_le_mul' (show μ (E j)≤_ from hTail j) (le_refl (K j))
    refine hTail'.trans ?_
    have hJ : (j:ℝ)≤(j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by norm_num : (2:ℕ)≠0) j
    have he : p*((j+1:ℕ):ℝ)^2-a*(j:ℝ)^2 ≤ 2*p+(j:ℝ)*(-1) := by
      rw [Nat.cast_succ]
      nlinarith [mul_nonneg hp (sq_nonneg ((j:ℝ)-1)),
        mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (j:ℝ))]
    unfold S r K
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,mul_assoc,mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg (-a*(j:ℝ)^2)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg (2*p)),← Real.exp_add,← Real.exp_add]
    apply mul_le_mul' le_rfl
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [he]))
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,lintegral_tsum (fun j ↦ (hf j).aemeasurable)]
  refine add_le_add hμ ((ENNReal.tsum_le_tsum hTerm).trans_eq ?_)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

end NHBandPoisson
