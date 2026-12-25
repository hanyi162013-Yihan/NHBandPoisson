module

public import NHBandPoisson.CrossoverCenterScalarPositiveTrace
public import NHBandPoisson.CrossoverFlatQuadraticTrace

/-! The exact finite positive trace-square is a cyclic lag sum of
shifted local edge terms. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Fin.IntCast Fin.NatCast

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix S S ℂ

set_option maxHeartbeats 3500000 in
theorem trace_ginibreCenterInverse_mul_scalarEdgeOffset_pair (d e : J) (f g : J→ℂ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    ((G⁻¹*crossoverCenterScalarEdgeOffset d f)*(G⁻¹*crossoverCenterScalarEdgeOffset e g)).trace =
      ∑ h : J, crossoverFlatBlockQuadraticLagCoefficient 0 false false false false d e h*
        ∑ i : J, f i*g (i+h) := by
  intro G
  let A (i : J) : M := Matrix.single (.inr i) (.inr (i+d)) (f i)
  let B (j : J) : M := Matrix.single (.inr j) (.inr (j+e)) (g j)
  have hUnit : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  have hEntry (i j : J) : ((G⁻¹*A i)*(G⁻¹*B j)).trace =
      (G⁻¹ (.inr (j+e)) (.inr i)*G⁻¹ (.inr (i+d)) (.inr j))*(f i*g j) := by
    unfold B A
    rw [← Matrix.mul_assoc,Matrix.trace_mul_single,op_smul_eq_mul,Matrix.mul_apply,
      Finset.sum_eq_single (Sum.inr (i+d)),Matrix.mul_single_apply_same]
    · ring
    · intro p _ hp
      rw [Matrix.mul_single_apply_of_ne (f i) _ _ _ _ hp _,zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hTerm (i h : J) : ((G⁻¹*A i)*(G⁻¹*B (i+h))).trace =
      crossoverFlatBlockQuadraticLagCoefficient 0 false false false false d e h*(f i*g (i+h)) := by
    rw [hEntry]
    unfold crossoverFlatBlockQuadraticLagCoefficient
    rw [add_assoc,show G⁻¹ (.inr (i+(h+e))) (.inr i)=G⁻¹ (.inr (h+e)) (.inr 0) from
      ginibreFlatAugmentedSiteEdge_inv_offset 0 hUnit false false i (h+e)]
    have heq : i+d=(i+h)+(d-h) := by abel
    rw [heq, show G⁻¹ (.inr ((i+h)+(d-h))) (.inr (i+h))=G⁻¹ (.inr (d-h)) (.inr 0) from
      ginibreFlatAugmentedSiteEdge_inv_offset 0 hUnit false false (i+h) (d-h)]
    rfl
  change ((G⁻¹*(∑ i,A i))*(G⁻¹*(∑ i,B i))).trace= _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  change (∑ j, ∑ i, ((G⁻¹*A i)*(G⁻¹*B j)).trace)=_
  rw [Finset.sum_comm]
  have hRow (i : J) : (∑ j, ((G⁻¹*A i)*(G⁻¹*B j)).trace)=
      ∑ h, crossoverFlatBlockQuadraticLagCoefficient 0 false false false false d e h*(f i*g (i+h)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    exact Finset.sum_congr rfl (fun h _ ↦ hTerm i h)
  simp_rw [hRow]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

local notation "Entry" => ℤ × ℤ × ℚ

def crossoverCenterScalarPositiveStencilTerm (u : Entry) (b : J→ℝ) : M :=
  crossoverCenterScalarEdgeOffset (Int.cast (u.2.1-u.1))
    (fun i ↦ ((u.2.2:ℂ)/9)*(b (i-Int.cast u.1):ℂ))

set_option maxHeartbeats 4400000 in
theorem crossoverCenterScalarPositiveLinear_eq_stencil (b : J→ℝ) :
    crossoverCenterScalarPositiveLinear b =
      (crossoverScalarPositiveEdgeLinearEntries.map (fun u ↦ crossoverCenterScalarPositiveStencilTerm u b)).sum := by
  ext i j
  cases i <;> cases j <;>
    simp only [crossoverCenterScalarPositiveLinear, crossoverScalarPositiveEdgeLinearEntries,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, crossoverCenterScalarPositiveStencilTerm,
      Matrix.add_apply, crossoverCenterScalarEdgeOffset_apply, add_zero]
  rename_i i j
  norm_num
  simp only [← sub_eq_add_neg]
  split_ifs <;> ring

private theorem trace_mul_list_sum_mul_list_sum (A : M) {α β : Type*} (s : List α) (t : List β)
    (X : α→M) (Y : β→M) :
    ((A*(s.map X).sum)*(A*(t.map Y).sum)).trace =
      (s.map fun u ↦ (t.map fun v ↦ ((A*X u)*(A*Y v)).trace).sum).sum := by
  have hSingle (u : α) : ((A*X u)*(A*(t.map Y).sum)).trace =
      (t.map fun v ↦ ((A*X u)*(A*Y v)).trace).sum := by
    induction t with
    | nil => simp
    | cons v t ih => simp only [List.map_cons,List.sum_cons,Matrix.mul_add,Matrix.trace_add,ih]
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [List.map_cons,List.sum_cons,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,hSingle,ih]

/-- The lag coefficient is indexed by the increment sites of the
stencil terms, which makes the stationary covariance factor explicit. -/
def crossoverCenterScalarPositiveStencilLag (u v : Entry) (h : J) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  G⁻¹ (.inr (h+Int.cast (v.2.1-u.1))) (.inr 0)*
    G⁻¹ (.inr (Int.cast (u.2.1-v.1)-h)) (.inr 0)

set_option maxHeartbeats 5300000 in
theorem trace_ginibreCenterInverse_mul_scalarPositiveStencil_pair (u v : Entry) (b c : J→ℝ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    ((G⁻¹*crossoverCenterScalarPositiveStencilTerm u b)*(G⁻¹*crossoverCenterScalarPositiveStencilTerm v c)).trace =
      ((u.2.2:ℂ)/9*((v.2.2:ℂ)/9))*∑ h : J, crossoverCenterScalarPositiveStencilLag u v h*
        ∑ i : J, (b i:ℂ)*(c (i+h):ℂ) := by
  intro G
  unfold crossoverCenterScalarPositiveStencilTerm
  rw [trace_ginibreCenterInverse_mul_scalarEdgeOffset_pair]
  simp only [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (Int.cast (v.1-u.1) : J))]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_addRight]
  rw [← Equiv.sum_comp (Equiv.addRight (Int.cast u.1 : J))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight, crossoverCenterScalarPositiveStencilLag,
    crossoverFlatBlockQuadraticLagCoefficient, ginibreSiteEdgeLabel, Bool.false_eq_true, ite_false, Int.cast_sub]
  have hi : i+(Int.cast u.1:J)-Int.cast u.1=i := by abel
  have hj : i+(Int.cast u.1:J)+(h+(Int.cast v.1-Int.cast u.1))-Int.cast v.1=i+h := by abel
  have ha : h+((Int.cast v.1:J)-Int.cast u.1)+(Int.cast v.2.1-Int.cast v.1)=
      h+(Int.cast v.2.1-Int.cast u.1) := by abel
  have hb : ((Int.cast u.2.1:J)-Int.cast u.1)-(h+(Int.cast v.1-Int.cast u.1))=
      Int.cast u.2.1-Int.cast v.1-h := by abel
  rw [hi,hj,ha,hb]
  ring

theorem trace_sq_ginibreCenterInverse_mul_scalarPositiveLinear (b : J→ℝ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let L := crossoverScalarPositiveEdgeLinearEntries
    ((G⁻¹*crossoverCenterScalarPositiveLinear b)^2).trace =
      (L.map fun u ↦ (L.map fun v ↦ ((u.2.2:ℂ)/9*((v.2.2:ℂ)/9))*
        ∑ h : J, crossoverCenterScalarPositiveStencilLag u v h*∑ i : J,(b i:ℂ)*(b (i+h):ℂ)).sum).sum := by
  intro G L
  rw [pow_two, crossoverCenterScalarPositiveLinear_eq_stencil, trace_mul_list_sum_mul_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact trace_ginibreCenterInverse_mul_scalarPositiveStencil_pair u v b b

end NHBandPoisson
