module

public import NHBandPoisson.CrossoverArcOrdinarySourceMultiplier
public import NHBandPoisson.GinibreBandedInverse

/-! With the physical microscopic scale, the ordinary determinant log
differs from its trace expansion by order inverse width on bounded charts. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ

private theorem ginibreComplexFrobeniusSq_le_dim_mul_opNorm_sq (Q : M) :
    ginibreComplexFrobeniusSq Q ≤ (k + 1 : ℝ) * ‖Q‖ ^ 2 := by
  have h := ginibreComplexFrobeniusSq_mul_le Q (1 : M)
  have hI : ginibreComplexFrobeniusSq (1 : M) = k + 1 := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]
    simp
  rw [Matrix.mul_one, hI, mul_comm] at h
  exact h

theorem norm_crossoverArcOrdinarySourceLog_sub_trace_le_inv_width
    {J : Type*} [Fintype J] [Nonempty J] (n W : ℕ) (hW : 0 < W) (hn : n ≤ W)
    {t B : ℝ} (ht : 0 ≤ t)
    (hScale : (W : ℝ) * t * Fintype.card J = 1)
    (Q : J → M) (H : J → ℂ) (hQ : ∀ i, ‖Q i‖ ≤ B) (hSmall : t * B ≤ 1 / 2) :
    ‖crossoverArcOrdinarySourceLog n W t Q H -
      (W : ℂ) * (t : ℂ) * (∑ i, ((Q i).trace - H i))‖ ≤
      (2 * (k + 1 : ℝ) * B ^ 2 + ((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * B) / W := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hnr : (n : ℝ) ≤ W := by exact_mod_cast hn
  let J₀ : ℝ := Fintype.card J
  have hJ₀ : 1 ≤ J₀ := by
    unfold J₀
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := J))
  have hNorm (i : J) : ‖(t : ℂ) • Q i‖ ≤ t * B := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hQ i) ht
  have hSq (i : J) : ginibreComplexFrobeniusSq ((t : ℂ) • Q i) ≤ (k + 1 : ℝ) * (t * B) ^ 2 :=
    (ginibreComplexFrobeniusSq_le_dim_mul_opNorm_sq _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2) (by positivity))
  have hTr (i : J) : ‖(Q i).trace‖ ≤ (k + 1 : ℝ) * B := by
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      (norm_entry_le_ginibreL2OperatorNorm (Q i) j j).trans (hQ i)).trans_eq ?_)
    simp [nsmul_eq_mul]
  have hSqSum : (∑ i : J, ginibreComplexFrobeniusSq ((t : ℂ) • Q i)) ≤ J₀ * ((k + 1 : ℝ) * (t * B) ^ 2) :=
    (Finset.sum_le_sum fun i _ => hSq i).trans_eq (by simp [J₀, nsmul_eq_mul])
  have hTrSum : (∑ i : J, ‖(Q i).trace‖) ≤ J₀ * ((k + 1 : ℝ) * B) :=
    (Finset.sum_le_sum fun i _ => hTr i).trans_eq (by simp [J₀, nsmul_eq_mul])
  have hNt : (n : ℝ) * t ≤ 1 := calc
    _ ≤ (W : ℝ) * t := mul_le_mul_of_nonneg_right hnr ht
    _ ≤ (W : ℝ) * t * J₀ := le_mul_of_one_le_right (by positivity) hJ₀
    _ = _ := hScale
  have hQt : (n : ℝ) * J₀ * t ^ 2 ≤ 1 / W := by
    apply (le_div_iff₀ hWr).mpr
    calc
      _ = ((W : ℝ) * t * J₀) * ((n : ℝ) * t) := by ring
      _ ≤ _ := by rw [show (W : ℝ) * t * J₀ = 1 from hScale, one_mul]; exact hNt
  have hT : t * J₀ = 1 / W := by
    apply (eq_div_iff hWr.ne').mpr
    calc
      _ = (W : ℝ) * t * J₀ := by ring
      _ = _ := hScale
  refine (norm_crossoverArcOrdinarySourceLog_sub_trace_le n W ht Q H (fun i => (hNorm i).trans hSmall)).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hnr), neg_sub]
  calc
    _ ≤ 2 * (n : ℝ) * (J₀ * ((k + 1 : ℝ) * (t * B) ^ 2)) +
        ((W : ℝ) - (n : ℝ)) * t * (J₀ * ((k + 1 : ℝ) * B)) :=
      add_le_add (mul_le_mul_of_nonneg_left hSqSum (by positivity))
        (mul_le_mul_of_nonneg_left hTrSum (mul_nonneg (sub_nonneg.mpr hnr) ht))
    _ = (2 * (k + 1 : ℝ) * B ^ 2) * ((n : ℝ) * J₀ * t ^ 2) +
        (((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * B) * (t * J₀) := by ring
    _ ≤ (2 * (k + 1 : ℝ) * B ^ 2) * (1 / W) +
        (((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * B) * (t * J₀) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hQt (by positivity)) _
    _ = _ := by rw [hT]; ring

end NHBandPoisson
