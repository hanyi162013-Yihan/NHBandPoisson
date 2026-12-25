module

public import NHBandPoisson.CrossoverCenterScalarPositiveTaylor
public import NHBandPoisson.GinibreFlatShiftedTrace

/-! The finite scalar positive edge jet uses only three cyclic offsets.
The linear trace vanishes exactly on a closed positive increment field. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "M" => Matrix S S ℂ

/-- Place a scalar array in one offset of the edge-edge block. -/
def crossoverCenterScalarEdgeOffset (d : J) (f : J → ℂ) : M :=
  ∑ i : J, Matrix.single (.inr i) (.inr (i+d)) (f i)

theorem crossoverCenterScalarEdgeOffset_apply (d : J) (f : J → ℂ) (i j : S) :
    crossoverCenterScalarEdgeOffset d f i j = match i,j with
      | .inr i,.inr j => if j=i+d then f i else 0
      | _,_ => 0 := by
  unfold crossoverCenterScalarEdgeOffset
  rw [Matrix.sum_apply]
  cases i <;> cases j <;> simp only [Matrix.single_apply, Sum.inr.injEq, Sum.inr_ne_inl,
     false_and, and_false, ite_false, Finset.sum_const_zero]
  rename_i i j
  by_cases h : j=i+d
  · subst j
    rw [Finset.sum_eq_single i]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro u _
    exact ite_eq_right (fun hu ↦ h (hu.2.symm.trans (congrArg (fun i ↦ i+d) hu.1)))

def crossoverCenterScalarPositiveLinear (b : J → ℝ) : M :=
  crossoverCenterScalarEdgeOffset 0 (fun i ↦ ((2*b i+(b (next i)-b (prev i))/3)/9:ℝ)) +
  crossoverCenterScalarEdgeOffset 1 (fun i ↦ ((2*b (next i)/3-b i/6)/9:ℝ)) +
  crossoverCenterScalarEdgeOffset (-1) (fun i ↦ ((2*b i/3-b (prev i)/6)/9:ℝ))

def crossoverCenterScalarPositiveSecond (b : J → ℝ) : M :=
  let Q (i : J) := crossoverScalarPositiveEdgeQuadratic (b (prev i)) (b i)
  crossoverCenterScalarEdgeOffset 0 (fun i ↦ (((Q (next i)).1+(Q i).2.2)/9:ℝ)) +
  crossoverCenterScalarEdgeOffset 1 (fun i ↦ ((Q (next i)).2.1/9:ℝ)) +
  crossoverCenterScalarEdgeOffset (-1) (fun i ↦ ((Q i).2.1/9:ℝ))

set_option maxHeartbeats 6700000 in
theorem crossoverCenterScalarPositiveTaylor_eq (b : J → ℝ) (t : ℝ) :
    crossoverCenterScalarPositiveTaylor b t = crossoverCenterScalarPositiveTaylor b 0 +
      (t:ℂ) • crossoverCenterScalarPositiveLinear b + (t:ℂ)^2 • crossoverCenterScalarPositiveSecond b := by
  have hn (i : J) : i+1=next i := (finRotate_apply i).symm
  have hp (i : J) : i+ -1=prev i := by
    apply (next).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
  ext i j
  change crossoverCenterScalarPositiveTaylor b t i j = crossoverCenterScalarPositiveTaylor b 0 i j +
    (t:ℂ)*crossoverCenterScalarPositiveLinear b i j + (t:ℂ)^2*crossoverCenterScalarPositiveSecond b i j
  cases i <;> cases j <;>
    simp only [crossoverCenterScalarPositiveTaylor, crossoverCenterScalarPositiveLinear,
      crossoverCenterScalarPositiveSecond, crossoverCenterScalarEdgeOffset_apply, Matrix.add_apply,
      crossoverCenterScalarPositiveLocalTaylor, mul_zero, add_zero, hn,hp,Equiv.symm_apply_apply]
  rename_i i j
  simp only [show i=j ↔ j=i from eq_comm]
  by_cases hF : j=next i
  · subst j
    simp only [Equiv.symm_apply_apply, ite_true]
    split_ifs <;> push_cast <;> ring
  · simp only [hF,ite_false]
    split_ifs <;> push_cast <;> ring

theorem trace_ginibreCenterInverse_mul_scalarEdgeOffset (d : J) (f : J → ℂ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    (G⁻¹*crossoverCenterScalarEdgeOffset d f).trace =
      G⁻¹ (.inr d) (.inr 0)*(∑ i : J, f i) := by
  intro G
  have hG : IsUnit G.det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  unfold crossoverCenterScalarEdgeOffset
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.trace_mul_single, op_smul_eq_mul]
  rw [show G⁻¹ (.inr (i+d)) (.inr i)=G⁻¹ (.inr d) (.inr 0) from
    ginibreFlatAugmentedSiteEdge_inv_offset 0 hG false false i d]

theorem trace_ginibreCenterInverse_mul_scalarPositiveLinear (b : J → ℝ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    (G⁻¹*crossoverCenterScalarPositiveLinear b).trace =
      ((2/9)*G⁻¹ (.inr 0) (.inr 0)+(1/18)*G⁻¹ (.inr 1) (.inr 0)+
        (1/18)*G⁻¹ (.inr (-1)) (.inr 0))*(∑ i : J, (b i:ℂ)) := by
  intro G
  unfold crossoverCenterScalarPositiveLinear
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_ginibreCenterInverse_mul_scalarEdgeOffset 0,
    trace_ginibreCenterInverse_mul_scalarEdgeOffset 1,
    trace_ginibreCenterInverse_mul_scalarEdgeOffset (-1)]
  have hn : (∑ i : J,(b (next i):ℂ))=∑ i : J,(b i:ℂ) := Equiv.sum_comp (next) (fun i ↦ (b i:ℂ))
  have hp : (∑ i : J,(b (prev i):ℂ))=∑ i : J,(b i:ℂ) := Equiv.sum_comp (prev) (fun i ↦ (b i:ℂ))
  have hD (i : J) : (((2*b i+(b (next i)-b (prev i))/3)/9:ℝ):ℂ) =
      (2/9:ℂ)*(b i:ℂ)+(1/27:ℂ)*((b (next i):ℂ)-(b (prev i):ℂ)) := by
    push_cast
    ring
  have hF (i : J) : (((2*b (next i)/3-b i/6)/9:ℝ):ℂ) =
      (2/27:ℂ)*(b (next i):ℂ)-(1/54:ℂ)*(b i:ℂ) := by
    push_cast
    ring
  have hP (i : J) : (((2*b i/3-b (prev i)/6)/9:ℝ):ℂ) =
      (2/27:ℂ)*(b i:ℂ)-(1/54:ℂ)*(b (prev i):ℂ) := by
    push_cast
    ring
  simp only [hD,hF,hP,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hn,hp]
  ring

theorem trace_ginibreCenterInverse_mul_scalarPositiveLinear_of_closed (b : J → ℝ)
    (hb : ∑ i, b i=0) :
    (((ginibreFlatAugmentedSiteEdge (l+1) 0)⁻¹)*crossoverCenterScalarPositiveLinear b).trace=0 := by
  rw [trace_ginibreCenterInverse_mul_scalarPositiveLinear, ← Complex.ofReal_sum, hb,
    Complex.ofReal_zero, mul_zero]

end NHBandPoisson
