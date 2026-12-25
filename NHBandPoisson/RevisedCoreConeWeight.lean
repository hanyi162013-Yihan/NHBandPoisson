module

public import NHBandPoisson.RevisedCoreConeShift

/-! Uniform cost for one of four translated directions on the Gaussian
shell. The constant is independent of the dimension and covariance. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate

namespace NHBandPoisson

variable {m W : ℕ}
local notation "V" => (Fin m → ℂ)

def revisedCoreWeight (W : ℕ) (b : Fin m → ℝ) (d v : V) :=
  directionPinDensity v * directionDensity W b d v

theorem measurable_revisedCoreWeight (W : ℕ) (b : Fin m → ℝ) (d : V) :
    Measurable (revisedCoreWeight W b d) := by
  have h := (measurable_directionDensity (W:=W) b).comp
    (show Measurable (fun x : V ↦ (d,x)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def] at h
  unfold revisedCoreWeight
  exact (measurable_directionPinDensity (I:=Fin m)).mul h

def revisedCoreMoveCost := 400 * Real.exp 800

theorem revisedCoreMoveCost_pos : 0 < revisedCoreMoveCost := by
  unfold revisedCoreMoveCost
  positivity

theorem revisedCore_weight_move (hm : 4 ≤ m) (hW : W ≤ 2*m)
    (b : Fin m → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 3) (a d v : V)
    (ha : directionTotal a = 1) (hv : v ∈ revisedCoreShell m)
    (hx : ‖gaussianRowAction a v‖ ≤ 1/4)
    (r : ℝ) (hr : 1 ≤ |r|) (hr' : |r| ≤ 4) (hc : r * revisedCoreCross b a v ≤ 0)
    (hd : ‖gaussianRowAction d v‖ ≤ 3*‖gaussianRowAction d (revisedCoreMove a r v)‖) :
    revisedCoreWeight W b d v ≤
      ENNReal.ofReal revisedCoreMoveCost * revisedCoreWeight W b d (revisedCoreMove a r v) := by
  let z := revisedCoreMove a r v
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 1/2 ≤ directionTotal v := by linarith [show (m:ℝ)/8 ≤ directionTotal v from hv.1]
  have ht' : 0 < directionTotal v := by linarith
  obtain ⟨h₀,h₁⟩ := revisedCore_total_move_bounds a v ha hx r hr hr'
  have hz : 0 < directionTotal z := ht'.trans_le h₀
  have h₂ := revisedCore_tilt_move b hb a v ha hW hv.1 ht' r hr' hc h₀
  have h₃ : directionLinear d v ≤ 400 * directionLinear d z := by
    have hh : directionTotal z ≤ 37*directionTotal v := by unfold z; linarith
    have hf : ‖gaussianRowAction d v‖^2 ≤ 9 * ‖gaussianRowAction d z‖^2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
    unfold directionLinear
    rw [← mul_div_assoc,div_le_div_iff₀ ht' hz]
    calc
      _ ≤ 9*‖gaussianRowAction d z‖^2 * (37*directionTotal v) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg ‖gaussianRowAction d z‖) ht'.le]
  have h₄ : Real.exp (-directionTotal v) * directionTilt W b v ≤
      Real.exp 800 * (Real.exp (-directionTotal z) * directionTilt W b z) := by
    unfold directionTilt z
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  have he (u : V) : revisedCoreWeight W b d u = ENNReal.ofReal
      (Real.pi⁻¹ ^ m * ((Real.exp (-directionTotal u) * directionTilt W b u) * directionLinear d u)) := by
    rw [revisedCoreWeight,revisedCore_pin_density,directionDensity,← ENNReal.ofReal_mul (by positivity)]
    simp only [mul_assoc]
  rw [he,he,← ENNReal.ofReal_mul revisedCoreMoveCost_pos.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.pi⁻¹ ^ m * ((Real.exp 800 * (Real.exp (-directionTotal z) * directionTilt W b z)) *
        (400 * directionLinear d z)) := by
      have : 0 ≤ directionLinear d v := directionLinear_nonneg _ _
      have : 0 < directionTilt W b z := Real.exp_pos _
      gcongr
    _ = _ := by unfold revisedCoreMoveCost z; ring

def revisedCoreStep (s : Bool × Bool) : ℝ :=
  if s.1 then (if s.2 then 1 else 2) else (if s.2 then -1 else -2)

theorem revisedCoreStep_bounds (s : Bool × Bool) : 1 ≤ |revisedCoreStep s| ∧ |revisedCoreStep s| ≤ 2 := by
  rcases s with ⟨_|_,_|_⟩ <;> norm_num [revisedCoreStep]

theorem revisedCore_weight_sum (hm : 4 ≤ m) (hW : W ≤ 2*m)
    (b : Fin m → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 3) (a d v : V)
    (ha : directionTotal a = 1) (hv : v ∈ revisedCoreShell m)
    (hx : ‖gaussianRowAction a v‖ ≤ 1/4) (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) :
    revisedCoreWeight W b d v ≤ ENNReal.ofReal revisedCoreMoveCost *
      ∑ s, revisedCoreWeight W b d (revisedCoreMove a (revisedCoreStep s * t) v) := by
  obtain ⟨r,s,hr,hr',h₀,h₁,hc⟩ : ∃ (r : ℝ) (s : Bool), 1 ≤ |r| ∧ |r| ≤ 2 ∧
      revisedCoreStep (s,true)*t = r ∧ revisedCoreStep (s,false)*t = 2*r ∧
      r * revisedCoreCross b a v ≤ 0 := by
    have hu : 0 < t := by linarith [ht.1]
    rcases le_total (revisedCoreCross b a v) 0 with h|h
    · exact ⟨t,true,by rw [abs_of_pos hu]; exact ht.1,by rw [abs_of_pos hu]; exact ht.2,
        by simp [revisedCoreStep],rfl,mul_nonpos_of_nonneg_of_nonpos hu.le h⟩
    · exact ⟨-t,false,by rw [abs_neg,abs_of_pos hu]; exact ht.1,
        by rw [abs_neg,abs_of_pos hu]; exact ht.2,by simp [revisedCoreStep],
        by simp [revisedCoreStep],mul_nonpos_of_nonpos_of_nonneg (by linarith) h⟩
  have aux (i : Bool) (r : ℝ) (he : revisedCoreStep (s,i)*t = r)
      (hr : 1 ≤ |r|) (hr' : |r| ≤ 4) (hc : r * revisedCoreCross b a v ≤ 0)
      (hd : ‖gaussianRowAction d v‖ ≤ 3*‖gaussianRowAction d (revisedCoreMove a r v)‖) :
      revisedCoreWeight W b d v ≤ ENNReal.ofReal revisedCoreMoveCost *
      ∑ s, revisedCoreWeight W b d (revisedCoreMove a (revisedCoreStep s * t) v) := by
    refine (revisedCore_weight_move hm hW b hb a d v ha hv hx r hr hr' hc hd).trans ?_
    rw [← he]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f:=fun t' ↦ revisedCoreWeight W b d (revisedCoreMove a (revisedCoreStep t' * t) v))
      (fun _ _ ↦ zero_le)
      (Finset.mem_univ (s,i))) zero_le
  rcases revisedCore_move_choice d a v r with h|h
  · exact aux true _ h₀ hr (by linarith) hc h
  · apply aux false _ h₁ _ _ _ h
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    · linarith

end NHBandPoisson
