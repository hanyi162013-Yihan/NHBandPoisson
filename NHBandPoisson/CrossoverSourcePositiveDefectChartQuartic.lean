module

public import NHBandPoisson.CrossoverSourcePositiveDefectPhysical

/-! A small coordinate chart lets each deleted regular site pay its
quartic loss from the same Jensen gap that controls the defect sites. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

theorem norm_le_of_ginibreHermitianTangentComponents_le {k : ℕ} (x : X[k+1]) {ε : ℝ}
    (hε : 0≤ε) (h : ∀ p, |ginibreHermitianTangentComponent x p|≤ε) : ‖x‖≤ε := by
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hε).2 fun i ↦ h (.inl i),
    (pi_norm_le_iff_of_nonneg hε).2 ?_⟩
  intro i
  have hr := h (.inr (.inl i))
  have hi := h (.inr (.inr i))
  change |Real.sqrt 2*(x.2 i).re|≤ε at hr
  change |Real.sqrt 2*(x.2 i).im|≤ε at hi
  have hR := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hI := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))] at hR hI
  apply le_of_sq_le_sq _ hε
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  nlinarith only [hR,hI]

set_option maxHeartbeats 5000000 in
theorem exists_crossoverSourcePositiveDefectChart_quartic_le (k : ℕ) {γ D : ℝ}
    (hγ : 0<γ) (hD : 0≤D) :
    ∃ c r : ℝ, 0<c ∧ c≤1 ∧ 0<r ∧
      ∀ x : X[k+1], (∀ p, |ginibreHermitianTangentComponent x p|≤r) →
        (c/2)*(∑ p, (ginibreHermitianTangentComponent x p)^2) ≤ (γ/4)*crossoverPositiveDefectSiteCost x ∧
        D*(ginibreFrameCoordinateSize x)^4 ≤ γ*crossoverPositiveDefectSiteCost x := by
  obtain ⟨r₀,c₀,hr₀,hc₀,hLower⟩ := exists_crossoverPositiveDefectSiteCost_quadratic_lower k
  let B := 2*Real.sqrt (Fintype.card K[k]:ℝ)
  have hB : 0<B := by
    have h : 0<Fintype.card K[k] := Fintype.card_pos_iff.mpr ⟨.inl 0⟩
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast h))
  let c := min 1 (γ*c₀/(2*B^2))
  let a := γ*c₀/(1+D*B^4)
  have ha : 0<a := by unfold a; positivity
  let r := min r₀ (Real.sqrt a)
  have hr : 0<r := lt_min hr₀ (Real.sqrt_pos.mpr ha)
  refine ⟨c,r,lt_min zero_lt_one (by positivity),min_le_left _ _,hr,?_⟩
  intro x hx
  have hX := norm_le_of_ginibreHermitianTangentComponents_le x hr.le hx
  have hSite := hLower x (hX.trans (min_le_left _ _))
  have hSize := ginibreFrameCoordinateSize_le_two_sqrt_card_mul_norm x
  change ginibreFrameCoordinateSize x≤B*‖x‖ at hSize
  have hSz := ginibreFrameCoordinateSize_nonneg x
  have h₂ := pow_le_pow_left₀ hSz hSize 2
  rw [mul_pow] at h₂
  refine ⟨?_,?_⟩
  · rw [← ginibreHermitianFrobeniusSq_eq_component,← ginibreFrameCoordinateSize_sq]
    have hC : (c/2)*B^2≤(γ/4)*c₀ := by
      have h := (le_div_iff₀ (by positivity : 0<2*B^2)).mp (min_le_right (1:ℝ) (γ*c₀/(2*B^2)))
      change c*(2*B^2)≤γ*c₀ at h
      linarith only [h]
    have hC₀ : 0≤c/2 := (half_pos (lt_min zero_lt_one (by positivity))).le
    calc
      _ ≤ (c/2)*(B^2*‖x‖^2) := mul_le_mul_of_nonneg_left h₂ hC₀
      _ = ((c/2)*B^2)*‖x‖^2 := by ring
      _ ≤ ((γ/4)*c₀)*‖x‖^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = (γ/4)*(c₀*‖x‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSite (by positivity)
  · have hR := (pow_le_pow_left₀ (norm_nonneg x) (hX.trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt ha.le)
    have hA : D*B^4*a≤γ*c₀ := by
      unfold a
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<1+D*B^4)]
      nlinarith only [show 0≤γ*c₀ from by positivity]
    calc
      _ ≤ D*(B*‖x‖)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSz hSize 4) hD
      _ = (D*B^4*‖x‖^2)*‖x‖^2 := by ring
      _ ≤ (D*B^4*a)*‖x‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) (sq_nonneg _)
      _ ≤ (γ*c₀)*‖x‖^2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = γ*(c₀*‖x‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSite hγ.le

end NHBandPoisson
