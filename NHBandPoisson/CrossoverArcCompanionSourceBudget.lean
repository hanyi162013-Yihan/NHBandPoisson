module

public import NHBandPoisson.CrossoverArcCompanionDefectDensity

/-! At the microscopic source scale a single quadratic budget controls the
pointwise energy, the determinant source cost, and the ordinary product cost. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem crossoverArcDefectSourceCost_le_of_budget {k l : ℕ}
    (a g : Fin (l+1) → ℂ) (w : ℂ) {B T G C K r : ℝ}
    (hT : 0≤T) (hC : 0≤C) (hK : 0≤K)
    (ha : ∀ i, ‖a i‖≤B) (hg : ∀ i, ‖g i‖≤1) :
    let L := ((l+1:ℕ):ℝ)
    let W := (k+1:ℝ)
    let t := B+‖w‖
    L≤T*W → W*L*t^2≤G → L*r^(k+1)≤1 →
      (∀ i, ‖a i+w*g i‖^2≤t^2) ∧ W*t^2≤G ∧
        crossoverArcDefectSourceCost k a g w B (t^2) C K r ≤
          C*(G+1)+4*K*Real.sqrt (T*G)+2*G := by
  intro L W t hLT hG hR
  have hL : 1≤L := by unfold L; exact_mod_cast Nat.succ_le_succ (Nat.zero_le l)
  have hW : 1≤W := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hB : 0≤B := (norm_nonneg _).trans (ha 0)
  have ht : 0≤t := add_nonneg hB (norm_nonneg _)
  have hq (i : Fin (l+1)) : ‖a i+w*g i‖^2≤t^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      _ ≤ ‖a i‖+‖w*g i‖ := norm_add_le _ _
      _ ≤ t := by rw [norm_mul]; exact add_le_add (ha i) (mul_le_of_le_one_right (norm_nonneg _) (hg i))
  have hQ : W*t^2≤G := (by
    calc
      W*t^2 ≤ W*L*t^2 := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hW) hL
      _ ≤ G := hG)
  have hLQ : L*t^2≤G := (by
    calc
      L*t^2 ≤ W*L*t^2 := by gcongr; exact le_mul_of_one_le_left (zero_le_one.trans hL) hW
      _ ≤ G := hG)
  have hs : L*t ≤ Real.sqrt (T*G) := by
    apply Real.le_sqrt_of_sq_le
    calc
      (L*t)^2 = L*(L*t^2) := by ring
      _ ≤ (T*W)*(L*t^2) := mul_le_mul_of_nonneg_right hLT (mul_nonneg (zero_le_one.trans hL) (sq_nonneg _))
      _ = T*(W*L*t^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG hT
  have hSum : (∑ i,‖a i+w*g i‖^2)≤L*t^2 := by
    simpa [L] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hq i)
  have hSumW : W*(∑ i,‖a i+w*g i‖^2) ≤ G := by
    exact (mul_le_mul_of_nonneg_left hSum (zero_le_one.trans hW)).trans
      ((mul_assoc W L (t^2)).symm.le.trans hG)
  have hBound : L*(‖w‖+4*B) ≤ 4*Real.sqrt (T*G) := by
    calc
      _ ≤ L*(4*t) := mul_le_mul_of_nonneg_left (by unfold t; linarith [norm_nonneg w]) (zero_le_one.trans hL)
      _ = 4*(L*t) := by ring
      _ ≤ _ := by linarith only [hs]
  refine ⟨hq,hQ,?_⟩
  change C*L*(t^2+r^(k+1))+K*L*(‖w‖+4*B)+2*W*(∑ i,‖a i+w*g i‖^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hLQ hR) hC,
    mul_le_mul_of_nonneg_left hBound hK,hSumW]

end NHBandPoisson
