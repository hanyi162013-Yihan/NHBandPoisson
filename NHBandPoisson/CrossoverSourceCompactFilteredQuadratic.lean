module

public import NHBandPoisson.CrossoverSourceCompactAngularQuadratic
public import NHBandPoisson.CrossoverCompactStandardizedQuartic

/-! The compact angular source quadratic, in the reference bridge's
standardized coordinates, has a uniform quadratic Lipschitz bound. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k × Fin k → ℝ)
local notation "E[" k "]" => (Fin k → Fin k → ℂ)

def crossoverSourceCompactAdjacentScore (k : ℕ) (x : V[k] × V[k]) : E[k] :=
  fun i j ↦ crossoverSourceAngularInverseQuadratic
    (crossoverCompactFrobeniusCoordinates k x.1) (crossoverCompactFrobeniusCoordinates k x.2) i j

theorem continuous_crossoverSourceCompactAdjacentScore (k : ℕ) :
    Continuous (crossoverSourceCompactAdjacentScore k) := by
  unfold crossoverSourceCompactAdjacentScore
  simp only [crossoverSourceAngularInverseQuadratic_eq]
  have h₁ : Continuous (fun x : V[k] × V[k] ↦ crossoverCompactFrobeniusCoordinates k x.1) :=
    (crossoverCompactFrobeniusCoordinates k).continuous.comp continuous_fst
  have h₂ : Continuous (fun x : V[k] × V[k] ↦ crossoverCompactFrobeniusCoordinates k x.2) :=
    (crossoverCompactFrobeniusCoordinates k).continuous.comp continuous_snd
  have hQ : Continuous (fun x : V[k] × V[k] ↦
      (1 / 6 : ℂ) • ((crossoverCompactFrobeniusCoordinates k x.1)^2 +
        (crossoverCompactFrobeniusCoordinates k x.2)^2) -
      (1 / 9 : ℂ) • (crossoverCompactFrobeniusCoordinates k x.1 -
        crossoverCompactFrobeniusCoordinates k x.2)^2) := by fun_prop
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hQ)

private theorem norm_crossoverSource_sq_sub_le {k : ℕ} (A B : M[k]) :
    ‖A^2 - B^2‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
  rw [show A^2 - B^2 = (A - B) * A + B * (A - B) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))

set_option maxHeartbeats 2600000 in
theorem norm_crossoverSourceCompactAdjacentScore_sub_le (k : ℕ) (x y : V[k] × V[k]) :
    ‖crossoverSourceCompactAdjacentScore k x - crossoverSourceCompactAdjacentScore k y‖ ≤
      (2 * (k : ℝ)^4) * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  let P := crossoverCompactFrobeniusCoordinates k
  let c := (k : ℝ)^2
  let a := max ‖x‖ ‖y‖
  let b := ‖x - y‖
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : 0 ≤ a := (norm_nonneg _).trans (le_max_left _ _)
  have hb : 0 ≤ b := norm_nonneg _
  have h₁ (v : V[k]) (hv : ‖v‖ ≤ a) : ‖P v‖ ≤ c * a :=
    (norm_crossoverCompactFrobeniusCoordinates_le v).trans (mul_le_mul_of_nonneg_left hv hc)
  have h₂ (v w : V[k]) (hvw : ‖v - w‖ ≤ b) : ‖P v - P w‖ ≤ c * b := by
    rw [← map_sub]
    exact (norm_crossoverCompactFrobeniusCoordinates_le (v-w)).trans (mul_le_mul_of_nonneg_left hvw hc)
  have hx₁ : ‖P x.1‖ ≤ c*a := h₁ x.1 ((norm_fst_le x).trans (le_max_left _ _))
  have hx₂ : ‖P x.2‖ ≤ c*a := h₁ x.2 ((norm_snd_le x).trans (le_max_left _ _))
  have hy₁ : ‖P y.1‖ ≤ c*a := h₁ y.1 ((norm_fst_le y).trans (le_max_right _ _))
  have hy₂ : ‖P y.2‖ ≤ c*a := h₁ y.2 ((norm_snd_le y).trans (le_max_right _ _))
  have hd₁ : ‖P x.1 - P y.1‖ ≤ c*b := h₂ x.1 y.1 (norm_fst_le (x - y))
  have hd₂ : ‖P x.2 - P y.2‖ ≤ c*b := h₂ x.2 y.2 (norm_snd_le (x - y))
  have hFirst : ‖(P x.1)^2 - (P y.1)^2‖ ≤ (2*c*a)*(c*b) := by
    refine (norm_crossoverSource_sq_sub_le _ _).trans (mul_le_mul ?_ hd₁ (norm_nonneg _) (by positivity))
    linarith only [hx₁, hy₁]
  have hSecond : ‖(P x.2)^2 - (P y.2)^2‖ ≤ (2*c*a)*(c*b) := by
    refine (norm_crossoverSource_sq_sub_le _ _).trans (mul_le_mul ?_ hd₂ (norm_nonneg _) (by positivity))
    linarith only [hx₂, hy₂]
  have hCross : ‖(P x.1 - P x.2)^2 - (P y.1 - P y.2)^2‖ ≤ (4*c*a)*(2*c*b) := by
    refine (norm_crossoverSource_sq_sub_le _ _).trans
      (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · have hX := norm_sub_le (P x.1) (P x.2)
      have hY := norm_sub_le (P y.1) (P y.2)
      linarith only [hx₁, hx₂, hy₁, hy₂, hX, hY]
    · rw [show (P x.1 - P x.2) - (P y.1 - P y.2) =
        (P x.1 - P y.1) - (P x.2 - P y.2) by abel]
      exact (norm_sub_le _ _).trans (by linarith only [hd₁, hd₂])
  let T := crossoverSourceAngularInverseQuadratic (P x.1) (P x.2) -
    crossoverSourceAngularInverseQuadratic (P y.1) (P y.2)
  have hT : ‖T‖ ≤ (2*(k:ℝ)^4)*a*b := by
    unfold T
    simp only [crossoverSourceAngularInverseQuadratic_eq]
    rw [show (1/6:ℂ) • ((P x.1)^2 + (P x.2)^2) - (1/9:ℂ) • (P x.1 - P x.2)^2 -
        ((1/6:ℂ) • ((P y.1)^2 + (P y.2)^2) - (1/9:ℂ) • (P y.1 - P y.2)^2) =
        (1/6:ℂ) • (((P x.1)^2 - (P y.1)^2) + ((P x.2)^2 - (P y.2)^2)) -
          (1/9:ℂ) • ((P x.1 - P x.2)^2 - (P y.1 - P y.2)^2) by
      simp only [smul_add, smul_sub]; abel]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, norm_div, norm_one, Complex.norm_ofNat]
    have hS := (norm_add_le ((P x.1)^2 - (P y.1)^2) ((P x.2)^2 - (P y.2)^2)).trans
      (add_le_add hFirst hSecond)
    refine (add_le_add (mul_le_mul_of_nonneg_left hS (by norm_num))
      (mul_le_mul_of_nonneg_left hCross (by norm_num))).trans ?_
    have hnon : 0 ≤ (k : ℝ)^4 * a * b := by positivity
    unfold c
    nlinarith only [hnon]
  have hEntry (i j : Fin k) : ‖T i j‖ ≤ (2*(k:ℝ)^4)*a*b :=
    (norm_entry_le_ginibreMatrixOperatorNorm T i j).trans hT
  change ‖fun i j : Fin k ↦ T i j‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hEntry i)

end NHBandPoisson
