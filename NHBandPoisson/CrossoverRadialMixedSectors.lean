module

public import NHBandPoisson.CrossoverRadialInterpolationError

/-! Tensorization of the local radial replacement. A sector integrates the
original polynomial on the variables that were not replaced at that site. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k p : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "E" => Fin k × Fin k
local notation "T" => Fin (p+1)
local notation "Slot" => Fin p → Option E

def crossoverRadialContourDifference (w : ℝ) (n : ℕ) (Ξ : M) (a : Slot) : ℂ :=
  ginibreNormalizedRadialTest w n Ξ (ginibreRadialMonomial a) -
    ∫ A,ginibreRadialMonomial a (A-Ξ) ∂ginibreScaledWishartLaw w (k+n) k

theorem crossoverRadialContourDifference_eq_grid (hk : 0<k) (w : ℝ≥0) (hw : 0<w)
    (n : ℕ) (Ξ : M) (a : Slot) :
    crossoverRadialContourDifference (w:ℝ) n Ξ a =
      ∑ t : E→T,crossoverRadialContourGridWeight (w:ℝ) n Ξ t *
        ginibreRadialMonomial a (crossoverRadialGridNode t) := by
  unfold crossoverRadialContourDifference
  rw [ginibreNormalizedRadialTest_monomial_eq_grid hk w hw n Ξ a,add_sub_cancel_left]

theorem prod_ginibreNormalizedRadialTest_expand_sectors {I : Type*} [DecidableEq I] (G : Finset I)
    (w : ℝ) (n : ℕ) (Ξ : I→M) (a : I→Slot) :
    (∏ i∈G,ginibreNormalizedRadialTest w n (Ξ i) (ginibreRadialMonomial (a i))) =
      ∑ D ∈ G.powerset, (∏ i∈D,crossoverRadialContourDifference w n (Ξ i) (a i)) *
        ∏ i∈G \ D, ∫ A,ginibreRadialMonomial (a i) (A-Ξ i) ∂ginibreScaledWishartLaw w (k+n) k := by
  classical
  let F (i : I) := crossoverRadialContourDifference w n (Ξ i) (a i)
  let G₀ (i : I) := ∫ A,ginibreRadialMonomial (a i) (A-Ξ i) ∂ginibreScaledWishartLaw w (k+n) k
  have h (i : I) : ginibreNormalizedRadialTest w n (Ξ i) (ginibreRadialMonomial (a i)) = F i+G₀ i :=
    (sub_add_cancel _ _).symm
  simp_rw [h]
  exact Finset.prod_add F G₀ G

theorem sum_prod_crossoverRadialContourDifference_sector {I J : Type*} [DecidableEq I] [Fintype J]
    (D : Finset I) (hk : 0<k) (w : ℝ≥0) (hw : 0<w) (n : ℕ) (Ξ : I→M)
    (a : J→I→Slot) (c : J→ℂ) :
    (∑ j,c j*∏ i : D,crossoverRadialContourDifference (w:ℝ) n (Ξ i.val) (a j i.val)) =
      ∑ t : D→E→T, (∏ i : D,crossoverRadialContourGridWeight (w:ℝ) n (Ξ i.val) (t i)) *
        ∑ j,c j*∏ i : D,ginibreRadialMonomial (a j i.val) (crossoverRadialGridNode (t i)) := by
  classical
  simp_rw [crossoverRadialContourDifference_eq_grid hk w hw,Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem norm_sum_prod_crossoverRadialContourDifference_sector_le {I J : Type*} [DecidableEq I] [Fintype J]
    (D : Finset I) (hk : 0<k) (w : ℝ≥0) (hw : 0<w) (n : ℕ) (Ξ : I→M)
    (a : J→I→Slot) (c : J→ℂ) {B ε : ℝ} (hB : 0≤B) (_hε : 0≤ε)
    (hWeight : ∀ i : D,(∑ t : E→T,‖crossoverRadialContourGridWeight (w:ℝ) n (Ξ i.val) t‖)≤ε)
    (hMark : ∀ t : D→E→T,
      ‖∑ j,c j*∏ i : D,ginibreRadialMonomial (a j i.val) (crossoverRadialGridNode (t i))‖≤B) :
    ‖∑ j,c j*∏ i : D,crossoverRadialContourDifference (w:ℝ) n (Ξ i.val) (a j i.val)‖ ≤
      B*ε^D.card := by
  classical
  rw [sum_prod_crossoverRadialContourDifference_sector D hk w hw n Ξ a c]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_prod]
  refine (Finset.sum_le_sum (fun t _ ↦ mul_le_mul_of_nonneg_left (hMark t) (by positivity))).trans ?_
  rw [← Finset.sum_mul]
  have hSum := Fintype.prod_sum (fun (i : D) (t : E→T) ↦
    ‖crossoverRadialContourGridWeight (w:ℝ) n (Ξ i.val) t‖)
  rw [← hSum]
  have hProd : (∏ i : D,∑ t : E→T,‖crossoverRadialContourGridWeight (w:ℝ) n (Ξ i.val) t‖)≤ε^D.card := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_coe] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun i : D ↦ fun _ ↦
        Finset.sum_nonneg fun t _ ↦ norm_nonneg (crossoverRadialContourGridWeight (w:ℝ) n (Ξ i.val) t))
        (fun i _ ↦ hWeight i)
  exact (mul_le_mul_of_nonneg_right hProd hB).trans_eq (mul_comm _ _)

end NHBandPoisson
