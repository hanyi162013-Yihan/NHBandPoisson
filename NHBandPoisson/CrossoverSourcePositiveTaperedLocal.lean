module

public import NHBandPoisson.GinibreSchurFrameGaugeBounds
public import NHBandPoisson.CrossoverTaperedSummationByParts

/-! The cross term at a regular edge is bounded in the frame at the
endpoint supplying the inverse. The two-inverse term gains one more
power of the neighboring increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement
local notation "S" => frameMassThreePointAverage
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverSourcePositiveSiteCost (e : Equiv.Perm J) (H : J → Mˣ) (T : M) (i : J) : ℝ :=
  (Tᴴ*G (H i)*T*(S e (G ∘ H) i)⁻¹).trace.re

theorem crossoverSourcePositiveSiteCost_nonneg (e : Equiv.Perm J) (H : J → Mˣ) (T : M) (i : J) :
    0 ≤ crossoverSourcePositiveSiteCost e H T i := by
  exact (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _
    ((frameMassGram_posDef (H i)).posSemidef.conjTranspose_mul_mul_same T)
    ((frameMassThreePointAverage_posDef e (G ∘ H) (fun j ↦ frameMassGram_posDef (H j)) i).inv.posSemidef))).1

theorem sum_crossoverSourcePositiveSiteCost [Fintype J] (e : Equiv.Perm J) (H : J → Mˣ) (T : M) :
    ∑ i, crossoverSourcePositiveSiteCost e H T i = ginibreSchurFrameCost (G ∘ H) (S e (G ∘ H)) T := by
  simp only [crossoverSourcePositiveSiteCost,ginibreSchurFrameCost,ginibreSchurFramePairing,
    Complex.re_sum,Function.comp_apply]

private theorem ginibreSchurFrameGauge_HS_sq_le {A : M} {b : ℝ} (h : ‖A‖ ≤ b) :
    HS A ≤ ((Fintype.card I:ℝ)*b)^2 := by
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _j : I, ∑ _i : I, b^2 := Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((norm_entry_le_ginibreL2OperatorNorm A i j).trans h) _
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

set_option maxHeartbeats 1500000 in
private theorem norm_trace_crossoverSourcePositive_edge_in_frame
    (e : Equiv.Perm J) (H : J → Mˣ) (T A B : M) (i : J) {a b : ℝ}
    (hEll : (((H i:M)ᴴ*(S e (G ∘ H) i)⁻¹*(H i:M)-(1/2:ℂ) • (1:M))).PosSemidef)
    (hA : ‖(H i:M)⁻¹*A*(H i:M)⁻¹ᴴ‖ ≤ a)
    (hB : ‖(H i:M)ᴴ*B*(H i:M)‖ ≤ b) :
    ‖(Tᴴ*A*B).trace‖ ≤ (Fintype.card I:ℝ)*Real.sqrt (2*crossoverSourcePositiveSiteCost e H T i)*a*b := by
  let U := (H i:M)ᴴ*T*(H i:M)⁻¹ᴴ
  let P := (H i:M)⁻¹*A*(H i:M)⁻¹ᴴ
  let Q := (H i:M)ᴴ*B*(H i:M)
  let C := (H i:M)ᴴ*(S e (G ∘ H) i)⁻¹*(H i:M)
  let X := crossoverSourcePositiveSiteCost e H T i
  have hH : IsUnit (H i:M).det := (Matrix.isUnit_iff_isUnit_det _).mp (H i).isUnit
  have hEnergy : (1/2:ℝ)*HS U ≤ X := by
    have h := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _
      (Matrix.posSemidef_conjTranspose_mul_self U) hEll)).1
    change 0 ≤ (Uᴴ*U*(C-(1/2:ℂ) • (1:M))).trace.re at h
    have hG : (Uᴴ*U*C).trace.re = X := congrArg Complex.re
      (trace_ginibreSchurFrame_gauge_quadratic (H i:M) T (S e (G ∘ H) i)⁻¹ hH)
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num] at h
    simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
      smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,sub_nonneg,ginibreComplexFrobeniusSq_eq_trace_re,hG] using h
  have hX : 0 ≤ X := crossoverSourcePositiveSiteCost_nonneg e H T i
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  have hPQ : HS (P*Q) ≤ a^2*((Fintype.card I:ℝ)*b)^2 :=
    (ginibreComplexFrobeniusSq_mul_le _ _).trans (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hA 2) (ginibreSchurFrameGauge_HS_sq_le hB)
      (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg _))
  rw [← trace_ginibreSchurFrame_gauge_cross (H i:M) T A B hH]
  change ‖(Uᴴ*P*Q).trace‖ ≤ (Fintype.card I:ℝ)*Real.sqrt (2*X)*a*b
  apply le_of_sq_le_sq _ (by positivity)
  have h := sq_norm_trace_mul_le_ginibreComplexFrobeniusSq Uᴴ (P*Q)
  rw [← Matrix.mul_assoc,ginibreComplexFrobeniusSq_adj] at h
  calc
    _ ≤ HS U*HS (P*Q) := h
    _ ≤ (2*X)*(a^2*((Fintype.card I:ℝ)*b)^2) :=
      mul_le_mul (by linarith only [hEnergy]) hPQ (ginibreComplexFrobeniusSq_nonneg _) (by positivity)
    _ = _ := by simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*X)]; ring

variable [Nonempty I]

theorem norm_trace_crossoverSourcePositive_edge_inverseDifference
    (e : Equiv.Perm J) (H : J → Mˣ) (T : M) (r : J → ℝ) (i : J)
    (hPrev : r (e.symm i) ≤ 1/20) (hThis : r i ≤ 1/20) (hNext : r (e i) ≤ 1/20)
    (hForward : ‖(g e H i : M)-1‖ ≤ r i)
    (hForwardNext : ‖(g e H (e i) : M)-1‖ ≤ r (e i))
    (hBackward : ‖((g e H (e.symm i))⁻¹ : Mˣ).val-1‖ ≤ r (e.symm i)) :
    let F := G ∘ H
    let A := S e F
    ‖(Tᴴ*(F i-F (e i))*((A i)⁻¹-(A (e i))⁻¹)).trace‖ ≤
      (48*(Fintype.card I:ℝ))*Real.sqrt (2*crossoverSourcePositiveSiteCost e H T i)*
        r i*(r (e.symm i)+r i+r (e i)) := by
  intro F A
  obtain ⟨hEll,hGram,hInverse⟩ := ginibreSchurFrameGauge_local_bounds e H r i hPrev hThis hNext
    hForward hForwardNext hBackward
  exact (norm_trace_crossoverSourcePositive_edge_in_frame e H T _ _ i hEll hGram hInverse).trans_eq (by ring)

theorem norm_trace_crossoverSourcePositive_edge_inverse
    (e : Equiv.Perm J) (H : J → Mˣ) (T : M) (i : J) {r s : ℝ}
    (hPrev : r ≤ 1/20) (hThis : s ≤ 1/20)
    (hBackward : ‖((g e H (e.symm i))⁻¹ : Mˣ).val-1‖ ≤ r)
    (hForward : ‖(g e H i : M)-1‖ ≤ s) :
    let F := G ∘ H
    let A := S e F
    ‖(Tᴴ*(F i-F (e i))*(A i)⁻¹).trace‖ ≤
      (6*(Fintype.card I:ℝ))*Real.sqrt (2*crossoverSourcePositiveSiteCost e H T i)*s := by
  intro F A
  obtain ⟨hEll,hInverse⟩ := ginibreSchurFrameGauge_inverse_bound e H i hPrev hThis hBackward hForward
  have hGram := ginibreSchurFrameGauge_gram_difference_bound e H i (hThis.trans (by norm_num)) hForward
  exact (norm_trace_crossoverSourcePositive_edge_in_frame e H T _ _ i hEll hGram hInverse).trans_eq (by ring)

theorem norm_trace_crossoverSourcePositive_edge_next_inverse
    (e : Equiv.Perm J) (H : J → Mˣ) (T : M) (i : J) {r s : ℝ}
    (hThis : r ≤ 1/20) (hNext : s ≤ 1/20)
    (hBackward : ‖((g e H i)⁻¹ : Mˣ).val-1‖ ≤ r)
    (hForward : ‖(g e H (e i) : M)-1‖ ≤ s) :
    let F := G ∘ H
    let A := S e F
    ‖(Tᴴ*(F i-F (e i))*(A (e i))⁻¹).trace‖ ≤
      (6*(Fintype.card I:ℝ))*Real.sqrt (2*crossoverSourcePositiveSiteCost e H T (e i))*r := by
  intro F A
  have hS : S e.symm F = A := by
    funext j
    unfold A frameMassThreePointAverage
    congr 1
    rw [Equiv.symm_symm]
    abel
  have hCost : crossoverSourcePositiveSiteCost e.symm H T (e i) =
      crossoverSourcePositiveSiteCost e H T (e i) := by
    unfold crossoverSourcePositiveSiteCost
    rw [hS]
  have hIncrement (j : J) : g e.symm H j = (g e H (e.symm j))⁻¹ := by
    simp only [frameMassIncrement,_root_.mul_inv_rev,inv_inv,e.apply_symm_apply]
  have hBound := norm_trace_crossoverSourcePositive_edge_inverse e.symm H T (e i) hNext hThis
    (by rw [Equiv.symm_symm,hIncrement,e.symm_apply_apply,inv_inv]; exact hForward)
    (by rw [hIncrement,e.symm_apply_apply]; exact hBackward)
  change ‖(Tᴴ*(F (e i)-F (e.symm (e i)))*(S e.symm F (e i))⁻¹).trace‖ ≤ _ at hBound
  rw [hS,e.symm_apply_apply,hCost] at hBound
  rw [← norm_neg,← Matrix.trace_neg,← Matrix.neg_mul,← Matrix.mul_neg,neg_sub]
  exact hBound

end NHBandPoisson
