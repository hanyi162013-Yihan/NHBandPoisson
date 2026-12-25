module

public import NHBandPoisson.RevisedCoreConeShell

/-! A small value of a linear functional admits a translation in a
direction of bounded cost. Taking two lengths prevents cancellation
of the cofactor weight. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate

namespace NHBandPoisson

variable {m W : ℕ}
local notation "V" => (Fin m → ℂ)

def revisedCoreMove (a : V) (r : ℝ) (v : V) : V :=
  v + (r:ℂ) • (fun i ↦ conj (a i))

def revisedCoreCross (b : Fin m → ℝ) (a v : V) :=
  ∑ i, b i * (v i * a i).re

def revisedCoreEnergy (b : Fin m → ℝ) (v : V) :=
  ∑ i, b i * ‖v i‖^2

theorem revisedCore_action_move (d a : V) (r : ℝ) (v : V) :
    gaussianRowAction d (revisedCoreMove a r v) =
      gaussianRowAction d v + r * gaussianRowAction d (fun i ↦ conj (a i)) := by
  simp only [revisedCoreMove,gaussianRowAction,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _)

theorem revisedCore_action_move_self (a : V) (ha : directionTotal a = 1) (r : ℝ) (v : V) :
    gaussianRowAction a (revisedCoreMove a r v) = gaussianRowAction a v + r := by
  rw [revisedCore_action_move]
  change gaussianRowAction a v + r * (∑ i, a i * conj (a i)) = _
  rw [sum_mul_conj_eq_norm_sq,show ∑ i, ‖a i‖^2 = 1 from ha,Complex.ofReal_one,mul_one]

theorem revisedCore_energy_move (b : Fin m → ℝ) (a : V) (r : ℝ) (v : V) :
    revisedCoreEnergy b (revisedCoreMove a r v) =
      revisedCoreEnergy b v + r^2 * revisedCoreEnergy b a + 2 * r * revisedCoreCross b a v := by
  unfold revisedCoreEnergy revisedCoreCross revisedCoreMove
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,map_mul,
    Complex.conj_ofReal,Complex.conj_conj,mul_left_comm (v i) (r:ℂ),Complex.re_ofReal_mul]
  ring

theorem revisedCore_total_move (a : V) (ha : directionTotal a = 1) (r : ℝ) (v : V) :
    directionTotal (revisedCoreMove a r v) =
      directionTotal v + r^2 + 2 * r * (gaussianRowAction a v).re := by
  have h := revisedCore_energy_move (fun _ ↦ 1) a r v
  have h₀ (u : V) : revisedCoreEnergy (fun _ ↦ 1) u = directionTotal u := by
    simp [revisedCoreEnergy,directionTotal]
  have h₁ : revisedCoreCross (fun _ ↦ 1) a v = (gaussianRowAction a v).re := by
    change _ = Complex.reCLM (∑ i, a i * v i)
    rw [map_sum]
    simp [revisedCoreCross,mul_comm]
  simpa only [h₀,h₁,ha,mul_one] using h

theorem revisedCore_total_move_bounds (a v : V) (ha : directionTotal a = 1)
    (hv : ‖gaussianRowAction a v‖ ≤ 1/4) (r : ℝ) (hr : 1 ≤ |r|) (hr' : |r| ≤ 4) :
    directionTotal v ≤ directionTotal (revisedCoreMove a r v) ∧
      directionTotal (revisedCoreMove a r v) ≤ directionTotal v + 18 := by
  rw [revisedCore_total_move a ha]
  have h := (Complex.abs_re_le_norm (gaussianRowAction a v)).trans hv
  have h₁ : |2*r*(gaussianRowAction a v).re| ≤ |r| / 2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg r)]
  have h₂ : |r|^2 = r^2 := sq_abs _
  constructor <;> nlinarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]

theorem revisedCore_tilt_move (b : Fin m → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 3)
    (a v : V) (ha : directionTotal a = 1)
    (hW : W ≤ 2*m) (hs : (m:ℝ)/8 ≤ directionTotal v) (ht : 0 < directionTotal v)
    (r : ℝ) (hr : |r| ≤ 4) (hc : r * revisedCoreCross b a v ≤ 0)
    (hv : directionTotal v ≤ directionTotal (revisedCoreMove a r v)) :
    (W:ℝ) * directionAverage b (revisedCoreMove a r v) ≤ W * directionAverage b v + 768 := by
  have h₁ : revisedCoreEnergy b a ≤ 3 := by
    calc
      _ ≤ ∑ i, 3*‖a i‖^2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hb i).2 (sq_nonneg _)
      _ = 3 := by rw [← Finset.mul_sum,show ∑ i, ‖a i‖^2 = 1 from ha,mul_one]
  have h₂ : revisedCoreEnergy b (revisedCoreMove a r v) ≤ revisedCoreEnergy b v + 48 := by
    rw [revisedCore_energy_move]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r),sq_abs r,abs_nonneg r]
  have h₃ : 0 ≤ revisedCoreEnergy b v := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hb i).1 (sq_nonneg _)
  have h₄ : (W:ℝ) ≤ 2*m := by exact_mod_cast hW
  change (W:ℝ) * (revisedCoreEnergy b (revisedCoreMove a r v) /
      directionTotal (revisedCoreMove a r v)) ≤ W*(revisedCoreEnergy b v / directionTotal v) + 768
  calc
    _ ≤ W*((revisedCoreEnergy b v + 48)/directionTotal v) := by gcongr
    _ = W*(revisedCoreEnergy b v / directionTotal v) + W*(48/directionTotal v) := by ring
    _ ≤ _ := by
      gcongr
      rw [← mul_div_assoc]
      exact (div_le_iff₀ ht).mpr (by linarith)

theorem revisedCore_move_choice (d a : V) (v : V) (r : ℝ) :
    ‖gaussianRowAction d v‖ ≤ 3*‖gaussianRowAction d (revisedCoreMove a r v)‖ ∨
    ‖gaussianRowAction d v‖ ≤ 3*‖gaussianRowAction d (revisedCoreMove a (2*r) v)‖ := by
  let x := gaussianRowAction d (revisedCoreMove a r v)
  let y := gaussianRowAction d (revisedCoreMove a (2*r) v)
  have he : x+x-y = gaussianRowAction d v := by
    unfold x y
    rw [revisedCore_action_move,revisedCore_action_move]
    push_cast
    ring
  have h : ‖gaussianRowAction d v‖ ≤ ‖x‖ + ‖x‖ + ‖y‖ :=
    (congrArg norm he.symm).trans_le ((norm_sub_le _ _).trans
      (add_le_add_left (norm_add_le x x) _))
  change _ ≤ 3*‖x‖ ∨ _ ≤ 3*‖y‖
  by_cases hxy : ‖x‖ ≤ ‖y‖
  · right; linarith
  · left; linarith

end NHBandPoisson
