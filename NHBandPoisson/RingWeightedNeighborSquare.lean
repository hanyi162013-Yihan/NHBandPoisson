module

public import NHBandPoisson.RingGibbsLogRatioWeightedBound
public import NHBandPoisson.QuadraticRingIncrementExponentialMoment

/-! Weighted neighboring squares and their Gaussian moment bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def ringWeightedNeighborSquare {L : ℕ} (v x : Fin L → ℝ) : ℝ :=
  ∑ i, |v i| * ringNeighborSquare x i

theorem ringWeightedNeighborSquare_nonneg {L : ℕ} (v x : Fin L → ℝ) :
    0 ≤ ringWeightedNeighborSquare v x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (ringNeighborSquare_nonneg _ _)

theorem continuous_ringWeightedNeighborSquare {L : ℕ} (v : Fin L → ℝ) :
    Continuous (ringWeightedNeighborSquare v) := by
  unfold ringWeightedNeighborSquare ringNeighborSquare
  exact continuous_finsetSum _ fun i _ ↦ (((continuous_apply ((finRotate L).symm i)).pow 2).add
    ((continuous_apply i).pow 2) |>.add ((continuous_apply (finRotate L i)).pow 2)).const_mul _

theorem ringWeightedNeighborSquare_le_of_coordinate_dist_le {L : ℕ} (v x y : Fin L → ℝ)
    {d : ℝ} (_hd : 0 ≤ d) (hClose : ∀ i, |x i-y i| ≤ d) :
    ringWeightedNeighborSquare v x ≤ 2 * ringWeightedNeighborSquare v y + 6*d^2*(∑ i, |v i|) := by
  have hSquare (i : Fin L) : (x i)^2 ≤ 2*(y i)^2+2*d^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hClose i) 2
    rw [sq_abs] at h
    nlinarith only [h,sq_nonneg (x i-2*y i)]
  have hNeighbor (i : Fin L) : ringNeighborSquare x i ≤ 2*ringNeighborSquare y i+6*d^2 := by
    unfold ringNeighborSquare
    linarith only [hSquare i,hSquare ((finRotate L).symm i),hSquare (finRotate L i)]
  calc
    _ ≤ ∑ i, |v i| * (2*ringNeighborSquare y i+6*d^2) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hNeighbor i) (abs_nonneg _)
    _ = _ := by
      unfold ringWeightedNeighborSquare
      simp_rw [mul_add,Finset.sum_add_distrib,
        show ∀ i, |v i| *(2*ringNeighborSquare y i) = 2*(|v i| *ringNeighborSquare y i) by
          intro i; ring,
        mul_comm (6*d^2)]
      rw [Finset.mul_sum,Finset.sum_mul]

theorem integrable_and_integral_scaledIncrementSq_quadraticRing_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hW : 0 < W) (k : ℕ) (j : Fin (k+1)) :
    let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
    let f := fun y : RingIncrements (k+1) ↦ W * (y.val j)^2
    Integrable f Q ∧ (∫ y, f y ∂Q) ≤ 4*Real.exp (1/(2*(2*δ/9))) := by
  intro Q f
  let X (y : RingIncrements (k+1)) := Real.sqrt W*|y.val j|
  have hX : Measurable X := (continuous_abs.measurable.comp
    ((continuous_apply j).comp continuous_subtype_val).measurable).const_mul _
  have hX₀ (y : RingIncrements (k+1)) : 0 ≤ X y := by unfold X; positivity
  have hEq (y : RingIncrements (k+1)) : (X y)^2 = f y := by
    unfold X f
    rw [mul_pow,Real.sq_sqrt hW.le,sq_abs]
  have hMoment := lintegral_pow_le_factorial_mul_lintegral_exp Q hX hX₀ 2
  have hExp := lintegral_exp_abs_quadraticRingGaussianIncrementLaw_le hq hδ hδ' hBulk hW k j
  have hBound := hMoment.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hBound
  have hfin : (∫⁻ y, ENNReal.ofReal (f y) ∂Q) ≤ ENNReal.ofReal (4*Real.exp (1/(2*(2*δ/9)))) := by
    simp_rw [hEq] at hBound
    exact hBound.trans_eq (by norm_num [Nat.factorial_succ]; ring_nf)
  have hf : Measurable f := (funext hEq : (fun y ↦ (X y)^2) = f) ▸ (hX.pow_const 2)
  have hf₀ : ∀ᵐ y ∂Q, 0 ≤ f y := Filter.Eventually.of_forall fun y ↦ by rw [← hEq]; positivity
  have hI : Integrable f Q := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hf₀).mpr (hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hf₀] at hfin
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin⟩

theorem integrable_and_integral_scaledWeightedNeighborSquare_quadraticRing_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hW : 0 < W) (k : ℕ) (v : Fin (k+1) → ℝ) :
    let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
    let f := fun y : RingIncrements (k+1) ↦ W * ringWeightedNeighborSquare v y.val
    Integrable f Q ∧ (∫ y, f y ∂Q) ≤ (12*Real.exp (1/(2*(2*δ/9))))*(∑ i, |v i|) := by
  intro Q f
  let g (j : Fin (k+1)) (y : RingIncrements (k+1)) := W*(y.val j)^2
  let C := 4*Real.exp (1/(2*(2*δ/9)))
  let H (i : Fin (k+1)) (y : RingIncrements (k+1)) :=
    |v i| * (g ((finRotate (k+1)).symm i) y+g i y+g (finRotate (k+1) i) y)
  have hg (j : Fin (k+1)) : Integrable (g j) Q ∧ (∫ y, g j y ∂Q) ≤ C :=
    integrable_and_integral_scaledIncrementSq_quadraticRing_le hq hδ hδ' hBulk hW k j
  have hH (i : Fin (k+1)) : Integrable (H i) Q := by
    exact ((((hg _).1.add (hg i).1).add (hg _).1).const_mul _)
  have hEq (y : RingIncrements (k+1)) : f y = ∑ i, H i y := by
    unfold f ringWeightedNeighborSquare
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold H g ringNeighborSquare
    ring
  have hFun : f = fun y ↦ ∑ i, H i y := funext hEq
  rw [hFun]
  constructor
  · exact integrable_finsetSum _ fun i _ ↦ hH i
  · rw [integral_finsetSum _ (fun i _ ↦ hH i)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold H
    rw [integral_const_mul]
    change |v i| * (∫ y, (g ((finRotate (k+1)).symm i) + g i + g (finRotate (k+1) i)) y ∂Q) ≤ _
    rw [integral_add' ((hg ((finRotate (k+1)).symm i)).1.add (hg i).1)
      (hg (finRotate (k+1) i)).1,integral_add' (hg ((finRotate (k+1)).symm i)).1 (hg i).1]
    rw [mul_comm (12*Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := add_le_add (add_le_add (hg ((finRotate (k+1)).symm i)).2 (hg i).2) (hg (finRotate (k+1) i)).2
    exact h.trans_eq (by unfold C; ring)

end NHBandPoisson
