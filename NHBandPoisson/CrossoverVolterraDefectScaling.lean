module

public import NHBandPoisson.CrossoverVolterraStateEnergy
public import NHBandPoisson.GinibreBandedInverse

/-! At a positive-frame failure, factor the last single-step transfer
out of the state input. One scalar rescaling then controls the whole
input block and its matching state transition. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {L : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin L
local notation "I" => J × F
local notation "M" => Matrix F F ℂ

def crossoverVolterraDefectScale (H : J → M) (D : Finset J) (q : J) : ℝ :=
  if q ∈ D then (max 1 ‖ginibreVolterraSiteTransfer H q (ginibrePreviousSite q)‖)⁻¹ else 1

theorem crossoverVolterraDefectScale_pos_le_one (H : J → M) (D : Finset J) (q : J) :
    0 < crossoverVolterraDefectScale H D q ∧ crossoverVolterraDefectScale H D q ≤ 1 := by
  unfold crossoverVolterraDefectScale
  split_ifs
  · exact ⟨inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)),
      inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  · exact ⟨zero_lt_one,le_rfl⟩

theorem norm_crossoverVolterraDefectScale_mul_transfer_le
    (H : J → M) (hH : ∀ i, IsUnit (H i).det) (D : Finset J) {q b : J} {B : ℝ}
    (hGood : q ∉ D → ‖ginibreVolterraSiteTransfer H q b‖ ≤ B)
    (hBad : q ∈ D → ‖ginibreVolterraSiteTransfer H (ginibrePreviousSite q) b‖ ≤ B) :
    ‖(crossoverVolterraDefectScale H D q:ℂ) • ginibreVolterraSiteTransfer H q b‖ ≤ B := by
  by_cases hq : q ∈ D
  · let A := ginibreVolterraSiteTransfer H q (ginibrePreviousSite q)
    let M₀ := ginibreVolterraSiteTransfer H (ginibrePreviousSite q) b
    let t := (max 1 ‖A‖)⁻¹
    have ht : 0 ≤ t := inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _))
    have hA : t*‖A‖ ≤ 1 := by
      calc
        _ ≤ t*max 1 ‖A‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) ht
        _ = 1 := inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))
    rw [show crossoverVolterraDefectScale H D q = t by simp [crossoverVolterraDefectScale,hq,t,A],
      ← ginibreVolterraSiteTransfer_mul H hH q (ginibrePreviousSite q) b, norm_smul,
      Complex.norm_real,Real.norm_of_nonneg ht]
    calc
      _ ≤ t*(‖A‖*‖M₀‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) ht
      _ ≤ B := by rw [← mul_assoc]; exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (hBad hq)
  · simpa only [crossoverVolterraDefectScale,ite_eq_right hq,Complex.ofReal_one,one_smul] using hGood hq

theorem ginibreVolterraDefectScaledStateEnergy_le
    (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (s : J → J) (D : Finset J) (hs : Monotone s) (hStart : ∀ i, s i ≤ i) {B : ℝ} (hB : 0 ≤ B)
    (hOut : ∀ a i j, ‖ginibreVolterraSiteTransfer H a (s a) i j‖ ≤ B)
    (hGood : ∀ {q b}, ginibreVolterraActiveStart s q → s (ginibrePreviousSite q) ≤ b → b < q →
      q ∉ D → ‖ginibreVolterraSiteTransfer H q b‖ ≤ B)
    (hBad : ∀ {q b}, ginibreVolterraActiveStart s q → s (ginibrePreviousSite q) ≤ b → b < q →
      q ∈ D → ‖ginibreVolterraSiteTransfer H (ginibrePreviousSite q) b‖ ≤ B) :
    let P := Matrix.diagonal (fun i : I => (crossoverVolterraDefectScale H D i.1:ℂ))
    (∀ a q, ‖ginibreVolterraStateOutput H s a q‖ ≤ B) ∧
    (∀ a, ∑ q, ‖ginibreVolterraStateOutput H s a q‖^2 ≤ (Fintype.card F:ℝ)*B^2) ∧
    ginibreComplexFrobeniusSq (P*ginibreVolterraStateInput H s) ≤ (L:ℝ)*(Fintype.card F:ℝ)^2*B^2 ∧
    ginibreComplexFrobeniusSq (P*ginibreVolterraStateStep H s) ≤
      ((Finset.univ.filter (ginibreVolterraActiveStart s)).card:ℝ)*(Fintype.card F:ℝ)^2*B^2 := by
  apply ginibreVolterraScaledStateEnergy_le H s (fun q => (crossoverVolterraDefectScale H D q:ℂ)) hs hStart hB hOut
  intro q b hq hb hbq i j
  exact (norm_entry_le_ginibreL2OperatorNorm
    ((crossoverVolterraDefectScale H D q:ℂ) • ginibreVolterraSiteTransfer H q b) i j).trans
    (norm_crossoverVolterraDefectScale_mul_transfer_le H hH D (hGood hq hb hbq) (hBad hq hb hbq))

end NHBandPoisson
