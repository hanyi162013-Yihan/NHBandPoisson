module

public import NHBandPoisson.CrossoverDefectCoordinateSum

/-! Releasing both sum constraints at one site preserves the
exponential gain whenever that omitted site was an original defect. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem crossoverDefectExponent_le {a B x : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hBa : B ≤ a) :
    -3*a*crossoverDefectPenalty x+B*|x| ≤ B-a*crossoverDefectPenalty x := by
  by_cases hx : |x| ≤ 1
  · have hη : 0 ≤ crossoverDefectPenalty x :=
      le_min (sq_nonneg _) (abs_nonneg _)
    nlinarith only [mul_nonneg ha hη,mul_le_mul_of_nonneg_left hx hB]
  · have hη : crossoverDefectPenalty x = |x| := by
      unfold crossoverDefectPenalty
      apply min_eq_right
      rw [← sq_abs x, pow_two]
      exact le_mul_of_one_le_left (abs_nonneg _) (le_of_not_ge hx)
    rw [hη]
    nlinarith only [mul_le_mul_of_nonneg_right hBa (abs_nonneg x),mul_nonneg ha (abs_nonneg x),hB]

def crossoverDroppedDefectWeight (a B δ : ℝ) (defect : Prop) [Decidable defect] : ℝ :=
  Real.exp (2*B-if defect then a*min (δ^2) δ else 0)

theorem crossoverDefectPairWeight_le_dropped {a B δ p x : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hBa : B ≤ a) (hδ : 0 ≤ δ)
    (defect : Prop) [Decidable defect] (h : defect → δ ≤ |p| ∨ δ ≤ |x|) :
    Real.exp (-3*a*crossoverDefectPenalty p+B*|p|) *
      Real.exp (-3*a*crossoverDefectPenalty x+B*|x|) ≤
      crossoverDroppedDefectWeight a B δ defect := by
  have hη (t : ℝ) : 0 ≤ crossoverDefectPenalty t :=
    le_min (sq_nonneg _) (abs_nonneg _)
  have hLarge {t : ℝ} (ht : δ ≤ |t|) : min (δ^2) δ ≤ crossoverDefectPenalty t := by
    unfold crossoverDefectPenalty
    rw [← sq_abs t]
    exact min_le_min (pow_le_pow_left₀ hδ ht 2) ht
  rw [← Real.exp_add]
  unfold crossoverDroppedDefectWeight
  apply Real.exp_le_exp.mpr
  refine (add_le_add (crossoverDefectExponent_le ha hB hBa)
    (crossoverDefectExponent_le ha hB hBa)).trans ?_
  have hp := mul_nonneg ha (hη p)
  have hx := mul_nonneg ha (hη x)
  by_cases hD : defect
  · rw [ite_eq_left hD]
    rcases h hD with hP | hX
    · linarith only [hx,mul_le_mul_of_nonneg_left (hLarge hP) ha]
    · linarith only [hp,mul_le_mul_of_nonneg_left (hLarge hX) ha]
  · rw [ite_eq_right hD]
    linarith only [hp,hx]

/-- The loss of the two omitted Gaussian coordinates is exactly
one inverse pair volume after the other defect weights are integrated. -/
theorem crossoverDefectCoordinateIntegral_dropped_normalized_le {n : ℕ}
    (D : Finset (Fin n)) (i : Fin n)
    {c W B δ : ℝ} (hc : 0 < c) (hW : 1 ≤ W) (hB : 0 ≤ B) (hBa : B ≤ c*W) (hδ : 0 ≤ δ) :
    let C := 2 * (Real.exp B * (Real.sqrt (Real.pi/c)+2/c))^2/Real.pi
    (crossoverDefectCoordinateIntegral (D.erase i) (c*W) B δ).toReal *
      crossoverDroppedDefectWeight (c*W) B δ (i ∈ D) / (Real.pi/W)^(insert i D).card ≤
      (W/Real.pi)*Real.exp (2*B)*(max 1 C*Real.exp (-c*min (δ^2) δ*W))^D.card := by
  intro C
  let a := c*W
  let E := D.erase i
  let b := Real.pi/W
  let φ := Real.exp (-c*min (δ^2) δ*W)
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hb : 0 < b := by unfold b; positivity
  have hφ : 0 < φ := Real.exp_pos _
  have hC : 0 ≤ C := by unfold C; positivity
  have hCard : (insert i D).card = E.card+1 := by
    have he : insert i D = insert i E := by simp [E]
    rw [he,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  have hN : (crossoverDefectCoordinateIntegral E a B δ).toReal / b^E.card ≤ (C*φ)^E.card :=
    crossoverDefectCoordinateIntegral_normalized_le E hc hW hB hBa hδ
  let F := crossoverDroppedDefectWeight a B δ (i ∈ D)
  have hF : 0 ≤ F := Real.exp_nonneg _
  have hMul :
      (C*φ)^E.card*F ≤ Real.exp (2*B)*(max 1 C*φ)^D.card := by
    have hM : (C*φ)^E.card ≤ (max 1 C*φ)^E.card :=
      pow_le_pow_left₀ (mul_nonneg hC hφ.le) (mul_le_mul_of_nonneg_right (le_max_right _ _) hφ.le) _
    refine (mul_le_mul_of_nonneg_right hM hF).trans ?_
    by_cases hi : i ∈ D
    · have hE : E.card+1=D.card := by
        rw [← hCard,Finset.insert_eq_of_mem hi]
      have hFφ : F=Real.exp (2*B)*φ := by
        unfold F crossoverDroppedDefectWeight φ a
        rw [ite_eq_left hi,← Real.exp_add]
        congr 1
        ring
      rw [hFφ,← hE,pow_succ]
      have hφM : φ ≤ max 1 C*φ := le_mul_of_one_le_left hφ.le (le_max_left _ _)
      calc
        _ = Real.exp (2*B)*((max 1 C*φ)^E.card*φ) := by ring
        _ ≤ _ := by gcongr
    · have hE : E=D := Finset.erase_eq_of_notMem hi
      have hFB : F=Real.exp (2*B) := by simp [F,crossoverDroppedDefectWeight,hi]
      rw [hE,hFB,mul_comm]
  calc
    _ = b⁻¹*((crossoverDefectCoordinateIntegral E a B δ).toReal / b^E.card)*F := by
      change (crossoverDefectCoordinateIntegral E a B δ).toReal * F / b^(insert i D).card = _
      rw [hCard,pow_succ]
      field_simp
    _ ≤ b⁻¹*((C*φ)^E.card*F) := by
      rw [mul_assoc]
      gcongr
    _ ≤ b⁻¹*(Real.exp (2*B)*(max 1 C*φ)^D.card) :=
      mul_le_mul_of_nonneg_left hMul (inv_nonneg.mpr hb.le)
    _ = _ := by unfold b φ; rw [inv_div,← mul_assoc]

end NHBandPoisson
